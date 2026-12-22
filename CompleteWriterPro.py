import sys
import json
import re
import math
import base64
import uuid
import hashlib
import html
import os
import io
import time
import shutil
import subprocess
import threading
import tempfile
import platform
import urllib.request
from enum import Enum
import zipfile
import zlib
from collections import OrderedDict
from bisect import bisect_right, bisect_left

try:
    import pymupdf as fitz  # PyMuPDF (nya namnet)
except ImportError:
    try:
        import fitz  # PyMuPDF (äldre namn)
    except ImportError:
        fitz = None

from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QTabWidget, QFileDialog, QMessageBox,
    QWidget, QVBoxLayout, QHBoxLayout, QLineEdit, QPushButton, QListWidget,
    QListWidgetItem, QLabel, QInputDialog, QSplitter, QTreeWidget, QTreeWidgetItem,
    QTextEdit, QFontComboBox, QSpinBox, QCheckBox, QMenu, QFrame, QStatusBar,
    QGraphicsView, QGraphicsScene, QGraphicsPixmapItem,
    QGraphicsPathItem, QGraphicsLineItem, QGraphicsItem,
    QGraphicsObject, QGraphicsTextItem, QColorDialog, QComboBox,
    QTextBrowser, QGraphicsRectItem, QGraphicsSimpleTextItem, QDialog, QDialogButtonBox,
    QCompleter, QTableWidget, QTableWidgetItem, QHeaderView, QAbstractItemView, QTabBar, QToolButton, QSizePolicy,
    QScrollArea, QGraphicsOpacityEffect
)
from PyQt6.QtGui import (
    QMovie, QImageReader,
    QAction, QKeySequence, QShortcut, QFont, QTextCharFormat,
    QTextFormat, QColor, QTextCursor, QPixmap, QPen, QPainter,
    QPainterPath, QPainterPathStroker, QPolygonF, QBrush,
    QUndoStack, QUndoCommand, QImage, QIcon, QTextDocument, QTextImageFormat,
    QTextBlockFormat, QTextDocumentFragment, QTextDocumentWriter, QPdfWriter, QPageSize,
    QPageLayout, QSyntaxHighlighter, QMouseEvent, QCursor, QFontMetricsF
)
from PyQt6.QtCore import (
    Qt, pyqtSignal, QPoint, QLineF, QPointF, QRectF,
    QBuffer, QIODevice, QUrl, QTimer, QMarginsF, QRegularExpression, QMimeData, QEvent, QSize, QByteArray, QObject,
    QLocale, QSettings, QPropertyAnimation, QThread
)
try:
    from PyQt6.QtNetwork import QLocalServer, QLocalSocket
except Exception:       # QtNetwork saknas → bara en instans i taget kan inte styras, resten fungerar
    QLocalServer = QLocalSocket = None


try:
    from PyQt6.QtTextToSpeech import QTextToSpeech
    if not QTextToSpeech.availableEngines():
        QTextToSpeech = None
except Exception:       # QtTextToSpeech saknas eller saknar motor → uppläsning stängs av, resten fungerar
    QTextToSpeech = None

try:
    from PyQt6.QtSvg import QSvgRenderer
except Exception:       # QtSvg saknas → SVG-stöd stängs av, resten fungerar
    QSvgRenderer = None

RASTER_EXTS = (".png", ".jpg", ".jpeg", ".bmp", ".gif", ".webp", ".tif", ".tiff")
SVG_EXTS = (".svg", ".svgz")
IMAGE_EXTS = RASTER_EXTS + (SVG_EXTS if QSvgRenderer is not None else ())


_SVG_ATTR_RE = re.compile(rb"""([\w:.-]+)\s*=\s*("[^"]*"|'[^']*')""")
_SVG_UNITS = {b"": 1.0, b"px": 1.0, b"pt": 4.0 / 3.0, b"pc": 16.0, b"mm": 96.0 / 25.4, b"cm": 96.0 / 2.54, b"in": 96.0}


_SVG_NS = "http://www.w3.org/2000/svg"


def _svg_num(value: str | None) -> float | None:
    if value is None:
        return None
    m = re.match(r"\s*([-+]?[0-9]*\.?[0-9]+(?:[eE][-+]?[0-9]+)?)", value)
    return float(m.group(1)) if m else None


def _normalize_svg_text(data: bytes) -> bytes:
    """QtSvg slår ihop <tspan>-rader som har egna x/y/dy (typiskt från Inkscape) till en enda lång rad.
    Här delas varje positionerad tspan upp i ett eget <text>-element, vilket QtSvg ritar korrekt."""
    if b"<tspan" not in data:
        return data
    import xml.etree.ElementTree as ET
    try:
        for prefix, uri in (("", _SVG_NS), ("xlink", "http://www.w3.org/1999/xlink"),
                            ("sodipodi", "http://sodipodi.sourceforge.net/DTD/sodipodi-0.dtd"),
                            ("inkscape", "http://www.inkscape.org/namespaces/inkscape"),
                            ("dc", "http://purl.org/dc/elements/1.1/"),
                            ("cc", "http://creativecommons.org/ns#"),
                            ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#")):
            ET.register_namespace(prefix, uri)
        root = ET.fromstring(data)
    except Exception:
        return data
    text_tag, tspan_tag = f"{{{_SVG_NS}}}text", f"{{{_SVG_NS}}}tspan"
    changed = False
    for parent in list(root.iter()):
        for child in list(parent):
            if child.tag != text_tag:
                continue
            spans = [c for c in child if c.tag == tspan_tag]
            if not spans or not any(k in s.attrib for s in spans for k in ("x", "y", "dy")):
                continue
            base = {k: v for k, v in child.attrib.items() if k not in ("x", "y", "dx", "dy")}
            cur_x = _svg_num((child.get("x") or "").split()[0]) if child.get("x") else None
            cur_y = _svg_num((child.get("y") or "").split()[0]) if child.get("y") else None
            pieces = []
            if (child.text or "").strip():
                pieces.append(({}, child.text.strip(), cur_x, cur_y))
            for s in child:
                if s.tag != tspan_tag:
                    continue
                if s.get("x"):
                    cur_x = _svg_num(s.get("x").replace(",", " ").split()[0])
                if s.get("y"):
                    cur_y = _svg_num(s.get("y").replace(",", " ").split()[0])
                elif s.get("dy") and cur_y is not None:
                    cur_y += _svg_num(s.get("dy").replace(",", " ").split()[0]) or 0.0
                content = "".join(s.itertext())
                attrs = {k: v for k, v in s.attrib.items() if k not in ("x", "y", "dx", "dy")}
                if "style" in base and "style" in attrs:
                    attrs["style"] = base["style"].rstrip(";") + ";" + attrs["style"]
                pieces.append((attrs, content, cur_x, cur_y))
                if (s.tail or "").strip():
                    pieces.append(({}, s.tail.strip(), cur_x, cur_y))
            idx = list(parent).index(child)
            parent.remove(child)
            for n, (attrs, content, x, y) in enumerate(pieces):
                el = ET.Element(text_tag)
                el.attrib.update(base)
                el.attrib.update(attrs)
                if x is not None:
                    el.set("x", repr(x))
                if y is not None:
                    el.set("y", repr(y))
                el.text = content
                parent.insert(idx + n, el)
            changed = True
    if not changed:
        return data
    return ET.tostring(root, encoding="utf-8")


def _svg_length(value: bytes | None) -> float | None:
    """Absolut längd i px, eller None för t.ex. '100%' / saknas."""
    if not value:
        return None
    m = re.fullmatch(rb"\s*([0-9.]+(?:[eE][-+]?[0-9]+)?)\s*([a-zA-Z]*)\s*", value)
    if not m or m.group(2).lower() not in _SVG_UNITS:
        return None
    v = float(m.group(1)) * _SVG_UNITS[m.group(2).lower()]
    return v if v > 0 else None


def _svg_with_root(data: bytes, width: int, height: int, viewbox: tuple | None) -> bytes | None:
    """Skriver om rotelementets width/height/viewBox så att renderingen blir entydig."""
    m = re.search(rb"<svg\b[^>]*>", data, re.S)
    if not m:
        return None
    tag = m.group(0)
    attrs = [(k, v) for k, v in _SVG_ATTR_RE.findall(tag) if k.lower() not in (b"width", b"height", b"viewbox")]
    parts = [b"<svg"] + [k + b"=" + v for k, v in attrs]
    parts.append(b'width="%d" height="%d"' % (width, height))
    if viewbox is not None:
        parts.append(b'viewBox="%s"' % " ".join(repr(float(x)) for x in viewbox).encode())
    new_tag = b" ".join(parts) + (b"/>" if tag.rstrip().endswith(b"/>") else b">")
    return data[:m.start()] + new_tag + data[m.end():]


def _render_svg(data: bytes, w: int, h: int) -> QImage | None:
    renderer = QSvgRenderer(data)
    if not renderer.isValid():
        return None
    renderer.setAspectRatioMode(Qt.AspectRatioMode.KeepAspectRatio)
    img = QImage(w, h, QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(Qt.GlobalColor.transparent)
    painter = QPainter(img)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    renderer.render(painter, QRectF(0, 0, w, h))
    painter.end()
    return img


def svg_to_image(data: bytes, target_long_side: int = 2000) -> QImage | None:
    """Ritar en SVG i hög upplösning med genomskinlig bakgrund. Hanterar SVG-filer utan viewBox,
    med procent-/enhetsmått och med width/height som inte stämmer med viewBox (ritas då utan förvrängning)."""
    if QSvgRenderer is None or not data:
        return None
    data = _normalize_svg_text(data)
    m = re.search(rb"<svg\b[^>]*>", data, re.S)
    if not m:
        return None
    attrs = {k.lower(): v[1:-1] for k, v in _SVG_ATTR_RE.findall(m.group(0))}
    vb = None
    raw_vb = attrs.get(b"viewbox")
    if raw_vb:
        try:
            nums = [float(x) for x in re.split(rb"[\s,]+", raw_vb.strip())]
            if len(nums) == 4 and nums[2] > 0 and nums[3] > 0:
                vb = tuple(nums)
        except ValueError:
            vb = None
    w_attr, h_attr = _svg_length(attrs.get(b"width")), _svg_length(attrs.get(b"height"))

    crop_to_content = False
    if vb is not None:
        aspect_w, aspect_h = vb[2], vb[3]
    elif w_attr and h_attr:
        vb = (0.0, 0.0, w_attr, h_attr)
        aspect_w, aspect_h = w_attr, h_attr
    else:
        # Varken viewBox eller absoluta mått: rita på stor yta och beskär till innehållet.
        vb = (0.0, 0.0, 2000.0, 2000.0)
        aspect_w = aspect_h = 2000.0
        crop_to_content = True

    longest = max(aspect_w, aspect_h)
    scale = target_long_side / longest if longest < target_long_side else 1.0
    scale = min(scale, 4000.0 / longest)
    w = max(1, round(aspect_w * scale))
    h = max(1, round(aspect_h * scale))
    fixed = _svg_with_root(data, w, h, vb)
    if fixed is None:
        return None
    img = _render_svg(fixed, w, h)
    if img is None:
        return None
    if crop_to_content:
        rect = _alpha_bounds(img)
        if rect is None:
            return None
        pad = max(2, round(0.01 * max(rect.width(), rect.height())))
        rect = rect.adjusted(-pad, -pad, pad, pad).intersected(img.rect())
        img = img.copy(rect)
    return img


def _alpha_bounds(img: QImage):
    from PyQt6.QtCore import QRect
    w, h = img.width(), img.height()
    x0, y0, x1, y1 = w, h, -1, -1
    alpha = img.convertToFormat(QImage.Format.Format_Alpha8)
    ptr = alpha.constBits()
    ptr.setsize(alpha.sizeInBytes())
    buf = bytes(ptr)
    stride = alpha.bytesPerLine()
    for y in range(h):
        row = buf[y * stride:y * stride + w]
        if any(row):
            y0 = min(y0, y)
            y1 = max(y1, y)
            nz = [i for i, v in enumerate(row) if v]
            x0 = min(x0, nz[0])
            x1 = max(x1, nz[-1])
    if x1 < 0:
        return None
    return QRect(x0, y0, x1 - x0 + 1, y1 - y0 + 1)


def is_animated_gif(data: bytes) -> bool:
    """True om datan är en GIF med fler än en bildruta."""
    if not data[:6] in (b"GIF87a", b"GIF89a"):
        return False
    ba = QByteArray(data)
    buf = QBuffer(ba)
    buf.open(QIODevice.OpenModeFlag.ReadOnly)
    reader = QImageReader(buf)
    return reader.imageCount() > 1


def load_image_file(path: str) -> QImage | None:
    """Läser en bildfil (inklusive SVG) som QImage i full upplösning, eller None."""
    lower = path.lower()
    if lower.endswith(SVG_EXTS):
        try:
            with open(path, "rb") as f:
                data = f.read()
            if lower.endswith(".svgz"):
                import gzip
                data = gzip.decompress(data)
        except Exception:
            return None
        return svg_to_image(data)
    img = QImage(path)
    return None if img.isNull() else img


TAG_PROPERTY = QTextFormat.Property.UserProperty + 1
ACCENT_COLOR = "#5b8def"
GRID_SIZE = 32

_TAG_PALETTE = (
    "#6ba4ff", "#5cc896", "#e5c158", "#e8995a",
    "#b589e8", "#e57373", "#52c2b8", "#e39ab3"
)
_TAG_COLOR_CACHE: dict[str, QColor] = {}


def get_tag_color(tag: str) -> QColor:
    key = tag.lower()
    cached = _TAG_COLOR_CACHE.get(key)
    if cached is not None:
        return cached
    idx = int(hashlib.md5(key.encode("utf-8")).hexdigest(), 16) % len(_TAG_PALETTE)
    col = QColor(_TAG_PALETTE[idx])
    _TAG_COLOR_CACHE[key] = col
    return col


def _parse_tags(raw) -> list[str]:
    if not raw:
        return []
    if isinstance(raw, (list, tuple)):
        return [s for t in raw if (s := str(t).strip())]
    if isinstance(raw, str):
        return [s for t in raw.split(",") if (s := t.strip())]
    return []


def _get_item_id(item) -> str:
    return getattr(item, "node_id", None) or getattr(item, "group_id", "")


def _scrolling_row(layout) -> QWidget:
    """Lägger en verktygsrad i en vågrät rullningsyta, så att den inte tvingar fönstret (eller chatt-/inkorgspanelen)
    att vara bred: blir det trångt får raden en rullist i stället."""
    host = QWidget()
    host.setLayout(layout)
    layout.setContentsMargins(0, 0, 0, 0)
    area = QScrollArea()
    area.setWidget(host)
    area.setWidgetResizable(True)
    area.setFrameShape(QFrame.Shape.NoFrame)
    area.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
    area.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
    area.setMinimumWidth(120)
    area.setProperty("cwChrome", True)               # kan döljas av fokusläge / tonas bort av lugnt gränssnitt
    area.setFixedHeight(host.sizeHint().height() + 14)
    area.setStyleSheet("QScrollArea { background: transparent; } QScrollArea > QWidget > QWidget { background: transparent; }")
    return area


def _add_separator(layout: QHBoxLayout):
    sep = QFrame()
    sep.setFrameShape(QFrame.Shape.VLine)
    sep.setFixedHeight(18)
    sep.setStyleSheet("color: #2d323d;")
    layout.addSpacing(6)
    layout.addWidget(sep)
    layout.addSpacing(6)


def _snap_val(v: float, grid: int = GRID_SIZE) -> float:
    return round(v / grid) * grid


def _snap_point(pt: QPointF, grid: int = GRID_SIZE) -> QPointF:
    return QPointF(_snap_val(pt.x(), grid), _snap_val(pt.y(), grid))


# =====================================================================
# TEXTEDITOR-FLIK
# =====================================================================

_PROJECT_TAGS_PROVIDER = lambda: []  # sätts av MainWindow så dialogerna kan föreslå befintliga taggar


class _CommaCompleter(QCompleter):
    """Kompletterar bara det ord som skrivs efter senaste kommatecknet."""

    def splitPath(self, path: str):
        return [path.split(",")[-1].strip().lstrip("#")]

    def pathFromIndex(self, index):
        completion = super().pathFromIndex(index)
        line = self.widget().text() if self.widget() is not None else ""
        head = line.rsplit(",", 1)[0] + ", " if "," in line else ""
        return head + completion


class TagDialog(QDialog):
    def __init__(self, parent, title: str, prompt: str, existing: list[str]):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.setMinimumWidth(460)
        layout = QVBoxLayout(self)
        layout.addWidget(QLabel(prompt))

        self.edit = QLineEdit(", ".join(existing))
        known = sorted({t for t in _PROJECT_TAGS_PROVIDER()}, key=str.lower)
        completer = _CommaCompleter(known, self.edit)
        completer.setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
        completer.setFilterMode(Qt.MatchFlag.MatchContains)
        self.edit.setCompleter(completer)
        layout.addWidget(self.edit)

        if known:
            layout.addWidget(QLabel("Taggar i projektet (dubbelklicka för att lägga till/ta bort):"))
            self.list = QListWidget()
            self.list.setMaximumHeight(130)
            for t in known:
                it = QListWidgetItem(f"#{t}")
                it.setForeground(QBrush(get_tag_color(t)))
                it.setData(Qt.ItemDataRole.UserRole, t)
                self.list.addItem(it)
            self.list.itemDoubleClicked.connect(self._toggle)
            layout.addWidget(self.list)

        buttons = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        self.edit.setFocus()
        self.edit.setCursorPosition(len(self.edit.text()))

    def tags(self) -> list[str]:
        return _unique_tags(self.edit.text())

    def _toggle(self, item):
        tag = item.data(Qt.ItemDataRole.UserRole)
        current = self.tags()
        if tag in current:
            current.remove(tag)
        else:
            current.append(tag)
        self.edit.setText(", ".join(current))


def _unique_tags(text: str) -> list[str]:
    out: list[str] = []
    for part in text.split(","):
        t = part.strip().lstrip("#").strip()
        if t and t not in out:
            out.append(t)
    return out


def ask_tags(parent, title: str, prompt: str, existing: list[str]):
    """Returnerar listan med taggar (kan vara tom = rensa) eller None om användaren avbryter."""
    dlg = TagDialog(parent, title, prompt, existing)
    if dlg.exec() != QDialog.DialogCode.Accepted:
        return None
    return dlg.tags()


def _replace_in_list(tags: list[str], old: str, new: str | None) -> list[str]:
    out: list[str] = []
    for t in tags:
        t2 = new if t == old else t
        if t2 and t2 not in out:
            out.append(t2)
    return out


class TaggableTextEdit(QTextEdit):
    tagClicked = pyqtSignal(str)
    tagRemoved = pyqtSignal()
    sendToBoardRequested = pyqtSignal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMouseTracking(True)
        self.setAcceptRichText(True)

    # ---------- Bilder: full upplösning bevaras ----------
    @staticmethod
    def _mime_image(source) -> QImage | None:
        """Hämtar originalbilden (full upplösning) ur urklipp/drag-och-släpp."""
        if source.hasImage():
            data = source.imageData()
            img = None
            if isinstance(data, QImage):
                img = data
            elif isinstance(data, QPixmap):
                img = data.toImage()
            if img is not None and not img.isNull():
                return img
        if source.hasFormat("image/svg+xml"):
            img = svg_to_image(bytes(source.data("image/svg+xml")))
            if img is not None:
                return img
        if source.hasUrls():
            for url in source.urls():
                if url.isLocalFile():
                    path = url.toLocalFile()
                    if path.lower().endswith(IMAGE_EXTS):
                        img = load_image_file(path)
                        if img is not None:
                            return img
        return None

    def canInsertFromMimeData(self, source) -> bool:
        if self._mime_image(source) is not None:
            return True
        return super().canInsertFromMimeData(source)

    INTERNAL_MIME = "application/x-completewriterpro-text"

    def createMimeDataFromSelection(self):
        md = super().createMimeDataFromSelection()
        md.setData(self.INTERNAL_MIME, b"1")     # markerar kopiering inifrån programmet (behåller då formatering)
        return md

    math_color = "#e2e6ed"

    def insert_math_image(self, latex: str, cursor: QTextCursor | None = None, bg: str = "", fg: str = "") -> bool:
        img = render_latex(latex, self.math_color, 16.0, bg, fg)
        if img is None:
            return False
        name = math_resource_name(latex, bg, fg)
        self.document().addResource(QTextDocument.ResourceType.ImageResource, QUrl(name), img)
        w, h = math_image_logical_size(img)
        fmt = QTextImageFormat()
        fmt.setName(name)
        fmt.setWidth(w)
        fmt.setHeight(h)
        fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignMiddle)
        (cursor or self.textCursor()).insertImage(fmt)
        return True

    def insert_text_with_math(self, text: str, cursor: QTextCursor | None = None):
        """Klistrar in text där matte ($…$, {\\displaystyle …}) blir Unicode (enkelt) eller formelbilder."""
        cur = cursor or self.textCursor()
        for kind, val, disp in split_math_text(text):
            if kind == "text":
                cur.insertText(val)
                continue
            simple = latex_to_unicode(val)
            if simple is not None:
                cur.insertText(simple)
            elif not self.insert_math_image(val, cur):
                cur.insertText("$" + val + "$")
        if cursor is None:
            self.setTextCursor(cur)
            self.ensureCursorVisible()

    def refresh_math_images(self):
        """Ritar om alla formelbilder (t.ex. när pappret byter mellan mörkt och ljust)."""
        names = set()
        block = self.document().begin()
        while block.isValid():
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid() and frag.charFormat().isImageFormat():
                    nm = frag.charFormat().toImageFormat().name()
                    if nm.startswith("math_"):
                        names.add(nm)
                it += 1
            block = block.next()
        changed = False
        for nm in names:
            src = math_source_from_name(nm)
            img = render_latex(src, self.math_color, 16.0, math_bg_from_name(nm), math_fg_from_name(nm)) if src else None
            if img is not None:
                self.document().addResource(QTextDocument.ResourceType.ImageResource, QUrl(nm), img)
                changed = True
        if changed:
            self.document().markContentsDirty(0, max(1, self.document().characterCount()))
            self.viewport().update()

    def _is_dark_paper(self) -> bool:
        return self.math_color.lower() != "#1b1d21"

    def insert_formula_dialog(self, initial_latex: str | None = None):
        cur = self.textCursor()
        initial = cur.selectedText().replace("\u2029", "\n").strip() if cur.hasSelection() else ""
        if initial_latex is not None:
            initial = initial_latex
        res = FormulaDialog.get_full(self, initial, None, None, self._is_dark_paper(), "Infoga formel")
        if not res:
            return
        latex, bg, fg = res
        cur = self.textCursor()
        cur.removeSelectedText()
        if not self.insert_math_image(latex, cur, bg, fg):
            cur.insertText("$" + latex + "$")
        self.setTextCursor(cur)

    def edit_math_image(self, img_cursor: QTextCursor):
        name = img_cursor.charFormat().toImageFormat().name()
        src = math_source_from_name(name)
        if src is None:
            return
        old_bg, old_fg = math_bg_from_name(name), math_fg_from_name(name)
        res = FormulaDialog.get_full(self, src, old_bg, old_fg, self._is_dark_paper(), "Redigera formel")
        if not res or (res[0] == src and res[1] == old_bg and res[2] == old_fg):
            return
        latex, bg, fg = res
        cur = QTextCursor(img_cursor)
        cur.removeSelectedText()
        if not self.insert_math_image(latex, cur, bg, fg):
            cur.insertText("$" + latex + "$")

    def selection_to_formula(self):
        cur = self.textCursor()
        if not cur.hasSelection():
            return
        sel = cur.selectedText().replace("\u2029", "\n").strip()
        spans = find_math_spans(sel)
        latex = spans[0][2] if len(spans) == 1 and spans[0][0] == 0 and spans[0][1] == len(sel) else sel.strip("$").strip()
        if not latex:
            return
        simple = latex_to_unicode(latex)
        cur.removeSelectedText()
        if simple is not None:
            cur.insertText(simple)
        elif not self.insert_math_image(latex, cur):
            cur.insertText(sel)
        self.setTextCursor(cur)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            ic = self._image_cursor_at(event.position().toPoint())
            if ic is not None and ic.charFormat().toImageFormat().name().startswith("math_"):
                self.edit_math_image(ic)
                return
        super().mouseDoubleClickEvent(event)

    def insertFromMimeData(self, source):
        has_text = source.hasText() and bool(source.text().strip())
        # Bildfiler (även SVG) som släpps/kopieras som filer, samt SVG från t.ex. Inkscape, blir bilder.
        if (not source.hasFormat(self.INTERNAL_MIME) and not source.hasHtml()
                and (source.hasUrls() or source.hasFormat("image/svg+xml"))):
            file_img = self._mime_image(source)
            if file_img is not None:
                self.insert_image(file_img)
                return
        # Text utifrån (Wikipedia, webbsidor, Word) klistras alltid in som ren text, utan bakgrund och typsnitt.
        if has_text and not source.hasFormat(self.INTERNAL_MIME):
            self.insert_text_with_math(source.text())
            return
        # Formaterad text (t.ex. från Word) kan innehålla en förhandsbild av texten – klistra då in texten.
        if not (has_text and (source.hasHtml() or not source.hasImage())):
            img = self._mime_image(source)
            if img is not None:
                self.insert_image(img)
                return
        super().insertFromMimeData(source)

    def _display_width_limit(self) -> float:
        margin = self.document().documentMargin() * 2
        return max(160.0, self.viewport().width() - margin - 4)

    def insert_image(self, img: QImage, cursor: QTextCursor | None = None):
        name = f"img_{uuid.uuid4().hex[:12]}"
        doc = self.document()
        doc.addResource(QTextDocument.ResourceType.ImageResource, QUrl(name), img)
        dpr = img.devicePixelRatio() or 1.0
        w = img.width() / dpr
        h = img.height() / dpr
        limit = self._display_width_limit()
        if w > limit:
            h = h * limit / w
            w = limit
        fmt = QTextImageFormat()
        fmt.setName(name)
        fmt.setWidth(w)
        fmt.setHeight(h)
        (cursor or self.textCursor()).insertImage(fmt)

    def image_original(self, name: str) -> QImage | None:
        res = self.document().resource(QTextDocument.ResourceType.ImageResource, QUrl(name))
        if isinstance(res, QImage):
            return res
        if isinstance(res, QPixmap):
            return res.toImage()
        return None

    def _image_cursor_at(self, pos: QPoint) -> QTextCursor | None:
        base = self.cursorForPosition(pos)
        for back in (False, True):
            c = QTextCursor(base)
            if back and not c.movePosition(QTextCursor.MoveOperation.Left):
                continue
            if c.movePosition(QTextCursor.MoveOperation.Right, QTextCursor.MoveMode.KeepAnchor):
                if c.charFormat().isImageFormat():
                    return c
        return None

    def resize_image(self, cursor: QTextCursor, width: float | None):
        fmt = cursor.charFormat().toImageFormat()
        orig = self.image_original(fmt.name())
        if orig is None or orig.isNull():
            return
        dpr = orig.devicePixelRatio() or 1.0
        ow, oh = orig.width() / dpr, orig.height() / dpr
        if width is None:
            width = ow
        width = max(16.0, float(width))
        fmt.setWidth(width)
        fmt.setHeight(width * oh / ow)
        cursor.setCharFormat(fmt)

    def _is_point_on_char(self, pos: QPoint, char_pos: int) -> bool:
        doc = self.document()
        if char_pos < 0 or char_pos >= doc.characterCount() - 1:
            return False
        c_start = QTextCursor(doc)
        c_start.setPosition(char_pos)
        r_start = self.cursorRect(c_start)

        c_end = QTextCursor(doc)
        c_end.setPosition(char_pos + 1)
        r_end = self.cursorRect(c_end)

        if r_end.top() == r_start.top() and r_end.x() > r_start.x():
            left = r_start.x() - 2
            right = r_end.x() + 2
        else:
            left = r_start.x() - 2
            right = r_start.x() + 14

        top = r_start.top() - 2
        bottom = r_start.bottom() + 2
        return (left <= pos.x() <= right) and (top <= pos.y() <= bottom)

    def _tags_at_doc_pos(self, char_pos: int) -> list[str]:
        doc = self.document()
        if char_pos < 0 or char_pos >= doc.characterCount() - 1:
            return []
        block = doc.findBlock(char_pos)
        if not block.isValid():
            return []
        it = block.begin()
        while not it.atEnd():
            frag = it.fragment()
            if frag.isValid():
                f_start = frag.position()
                f_end = f_start + frag.length()
                if f_start <= char_pos < f_end:
                    return _parse_tags(frag.charFormat().property(TAG_PROPERTY))
            it += 1
        return []

    def get_tags_at_pos(self, pos: QPoint) -> tuple[list[str], int | None]:
        cursor = self.cursorForPosition(pos)
        doc_pos = cursor.position()

        for idx in (doc_pos, doc_pos - 1):
            if self._is_point_on_char(pos, idx):
                tags = self._tags_at_doc_pos(idx)
                if tags:
                    return tags, idx
        return [], None

    def get_tags_at_cursor(self, cursor: QTextCursor) -> list[str]:
        doc = self.document()
        if cursor.hasSelection():
            start = cursor.selectionStart()
            end = cursor.selectionEnd()
            if end <= start:
                return []
            found: list[str] = []
            seen: set[str] = set()
            block = doc.findBlock(start)
            while block.isValid() and block.position() < end:
                it = block.begin()
                while not it.atEnd():
                    frag = it.fragment()
                    if frag.isValid():
                        f_start = frag.position()
                        f_end = f_start + frag.length()
                        if f_end > start and f_start < end:
                            for t in _parse_tags(frag.charFormat().property(TAG_PROPERTY)):
                                if t not in seen:
                                    seen.add(t)
                                    found.append(t)
                    it += 1
                block = block.next()
            return found

        tags = _parse_tags(cursor.charFormat().property(TAG_PROPERTY))
        if not tags and not cursor.atEnd():
            tags = self._tags_at_doc_pos(cursor.position())
        return tags

    def clear_tags_in_cursor(self, cursor: QTextCursor):
        if not cursor.hasSelection():
            return
        clear_fmt = QTextCharFormat()
        clear_fmt.setProperty(TAG_PROPERTY, "")
        clear_fmt.setUnderlineStyle(QTextCharFormat.UnderlineStyle.NoUnderline)
        clear_fmt.setBackground(QColor(0, 0, 0, 0))
        cursor.mergeCharFormat(clear_fmt)
        self.tagRemoved.emit()

    def clear_tag_segment_at_pos(self, char_pos: int):
        if char_pos is None or char_pos < 0:
            return
        doc = self.document()
        target_tags = self._tags_at_doc_pos(char_pos)
        if not target_tags:
            return

        block = doc.findBlock(char_pos)
        if not block.isValid():
            return

        start = char_pos
        end = char_pos + 1
        it = block.begin()
        while not it.atEnd():
            frag = it.fragment()
            if frag.isValid():
                f_start = frag.position()
                f_end = f_start + frag.length()
                if _parse_tags(frag.charFormat().property(TAG_PROPERTY)) == target_tags:
                    if f_end >= start and f_start <= end:
                        start = min(start, f_start)
                        end = max(end, f_end)
            it += 1

        seg_cursor = QTextCursor(doc)
        seg_cursor.setPosition(start)
        seg_cursor.setPosition(end, QTextCursor.MoveMode.KeepAnchor)
        self.clear_tags_in_cursor(seg_cursor)

    def mouseMoveEvent(self, event):
        pos = event.position().toPoint()
        tags, _ = self.get_tags_at_pos(pos)
        if tags:
            self.viewport().setCursor(Qt.CursorShape.PointingHandCursor)
            tip = "Taggar: " + ", ".join(f"#{t}" for t in tags)
            if self.toolTip() != tip:
                self.setToolTip(tip)
        else:
            self.viewport().setCursor(Qt.CursorShape.IBeamCursor)
            if self.toolTip():
                self.setToolTip("")
        super().mouseMoveEvent(event)

    def mousePressEvent(self, event):
        pos = event.position().toPoint()
        if event.button() == Qt.MouseButton.LeftButton and not self.textCursor().hasSelection():
            tags, _ = self.get_tags_at_pos(pos)
            if tags:
                if len(tags) == 1:
                    self.tagClicked.emit(tags[0])
                else:
                    menu = QMenu(self)
                    for t in tags:
                        act = QAction(f"Visa #{t}", self)
                        act.triggered.connect(lambda _, tag=t: self.tagClicked.emit(tag))
                        menu.addAction(act)
                    menu.exec(event.globalPosition().toPoint())
                return
        super().mousePressEvent(event)

    def _image_menu(self, menu: QMenu, img_cursor: QTextCursor):
        menu.addSeparator()
        fmt = img_cursor.charFormat().toImageFormat()
        orig = self.image_original(fmt.name())
        info = f"{orig.width()}×{orig.height()} px" if orig is not None else ""
        act_size = menu.addAction(f"Ändra bildstorlek... ({info})" if info else "Ändra bildstorlek...")
        act_orig = menu.addAction("Originalstorlek")
        act_fit = menu.addAction("Anpassa till textbredd")

        def ask():
            cur_w = int(fmt.width()) or 400
            val, ok = QInputDialog.getInt(self, "Bildstorlek", "Visad bredd (px):", cur_w, 16, 6000, 10)
            if ok:
                self.resize_image(QTextCursor(img_cursor), val)

        act_size.triggered.connect(ask)
        act_orig.triggered.connect(lambda: self.resize_image(QTextCursor(img_cursor), None))
        act_fit.triggered.connect(lambda: self.resize_image(QTextCursor(img_cursor), self._display_width_limit()))

    def contextMenuEvent(self, event):
        pos = event.pos()
        tags, char_pos = self.get_tags_at_pos(pos)
        menu = self.createStandardContextMenu()
        img_cursor = self._image_cursor_at(pos)
        menu.addSeparator()
        act_formula = menu.addAction("Infoga formel...\tCtrl+M")
        act_formula.triggered.connect(self.insert_formula_dialog)
        if self.textCursor().hasSelection():
            act_sel_formula = menu.addAction("Gör markeringen till formel")
            act_sel_formula.triggered.connect(self.selection_to_formula)
        if img_cursor is not None:
            if img_cursor.charFormat().toImageFormat().name().startswith("math_"):
                act_edit = menu.addAction("Redigera formel...")
                act_edit.triggered.connect(lambda: self.edit_math_image(QTextCursor(img_cursor)))
            else:
                self._image_menu(menu, img_cursor)
        if self.textCursor().hasSelection():
            menu.addSeparator()
            act_send = menu.addAction("Skicka markering till anslagstavla")
            act_send.triggered.connect(self.sendToBoardRequested.emit)
        if tags and char_pos is not None:
            menu.addSeparator()
            for t in tags:
                act_show = menu.addAction(f"Visa översikt för #{t}")
                act_show.triggered.connect(lambda _, tag=t: self.tagClicked.emit(tag))
            act_del_seg = menu.addAction("Ta bort taggar från denna markering")
            act_del_seg.triggered.connect(lambda _, cp=char_pos: self.clear_tag_segment_at_pos(cp))
        elif self.textCursor().hasSelection() and self.get_tags_at_cursor(self.textCursor()):
            menu.addSeparator()
            act_del_sel = menu.addAction("Ta bort taggar i markerad text")
            act_del_sel.triggered.connect(lambda: self.clear_tags_in_cursor(self.textCursor()))
        menu.exec(event.globalPos())


class EditorTab(QWidget):
    tagSelected = pyqtSignal(str)
    contentChanged = pyqtSignal()
    SIZE_MIXED = 5  # specialvärde i storleksrutan = "blandade storlekar"
    sendToBoard = pyqtSignal(object)

    def __init__(self, title: str = "Dokument"):
        super().__init__()
        self.doc_title = title
        self.uid = str(uuid.uuid4())
        self.word_goal = 0
        self._spell = None
        self._init_ui()

    def _init_ui(self):
        layout = QVBoxLayout(self)
        layout.setContentsMargins(10, 10, 10, 6)
        layout.setSpacing(8)

        toolbar = QHBoxLayout()
        toolbar.setSpacing(6)

        for label, slot in [("Öppna", self.open_text_file), ("Spara som", self.save_text_file)]:
            btn = QPushButton(label)
            btn.clicked.connect(slot)
            toolbar.addWidget(btn)

        _add_separator(toolbar)

        self.font_box = QFontComboBox()
        self.font_box.setCurrentFont(QFont("Georgia"))
        self.font_box.setMaximumWidth(175)
        self.font_box.currentFontChanged.connect(self._on_font_family_picked)
        toolbar.addWidget(self.font_box)

        self.size_box = QSpinBox()
        self.size_box.setRange(self.SIZE_MIXED, 96)
        self.size_box.setSpecialValueText("–")
        self.size_box.setValue(14)
        self.size_box.setSuffix(" pt")
        self.size_box.setKeyboardTracking(False)
        self.size_box.valueChanged.connect(self._on_font_size_picked)
        toolbar.addWidget(self.size_box)

        self.style_buttons: dict[str, QPushButton] = {}
        for label, style, prop in [
            ("F", "font-weight: bold;", "bold"),
            ("K", "font-style: italic;", "italic"),
            ("U", "text-decoration: underline;", "underline")
        ]:
            btn = QPushButton(label)
            btn.setCheckable(True)
            btn.setFixedWidth(30)
            btn.setStyleSheet(f"{style}")
            btn.clicked.connect(lambda checked, p=prop: self._toggle_style(p, checked))
            self.style_buttons[prop] = btn
            toolbar.addWidget(btn)

        self.heading_box = QComboBox()
        self.heading_box.addItems(["Brödtext", "Rubrik 1", "Rubrik 2", "Rubrik 3"])
        self.heading_box.setToolTip("Styckeformat – rubriker syns i projektträdet")
        self.heading_box.activated.connect(self.apply_heading)
        toolbar.addWidget(self.heading_box)

        _add_separator(toolbar)

        self.btn_tag = QPushButton("Tagga markering")
        self.btn_tag.setProperty("accent", True)
        self.btn_tag.clicked.connect(self.tag_selection)
        toolbar.addWidget(self.btn_tag)

        self.btn_remove_tag = QPushButton("Rensa tagg")
        self.btn_remove_tag.clicked.connect(self.remove_tags_from_selection)
        toolbar.addWidget(self.btn_remove_tag)

        toolbar.addStretch()

        self.reading_column_toggle = QCheckBox("Läslinje")
        self.reading_column_toggle.setChecked(True)
        self.reading_column_toggle.setToolTip("Centrera texten i en behaglig läsbredd")
        self.reading_column_toggle.toggled.connect(self._update_column_width)
        toolbar.addWidget(self.reading_column_toggle)

        self.paper_dark_toggle = QCheckBox("Mörkt papper")
        self.paper_dark_toggle.setChecked(True)
        self.paper_dark_toggle.toggled.connect(self.toggle_paper_theme)
        toolbar.addWidget(self.paper_dark_toggle)

        layout.addWidget(_scrolling_row(toolbar))

        self.find_panel = QWidget()
        fl = QHBoxLayout(self.find_panel)
        fl.setContentsMargins(0, 0, 0, 0)
        fl.setSpacing(6)
        self.find_edit = QLineEdit()
        self.find_edit.setPlaceholderText("Sök...")
        self.find_edit.returnPressed.connect(lambda: self.find_in_text(False))
        self.replace_edit = QLineEdit()
        self.replace_edit.setPlaceholderText("Ersätt med...")
        self.find_case = QCheckBox("Versalkänslig")
        b_prev = QPushButton("◀")
        b_prev.setFixedWidth(34)
        b_prev.clicked.connect(lambda: self.find_in_text(True))
        b_next = QPushButton("▶")
        b_next.setFixedWidth(34)
        b_next.clicked.connect(lambda: self.find_in_text(False))
        b_rep = QPushButton("Ersätt")
        b_rep.clicked.connect(self.replace_current)
        b_all = QPushButton("Ersätt alla")
        b_all.clicked.connect(self.replace_all)
        b_close = QPushButton("✕")
        b_close.setFixedWidth(30)
        b_close.clicked.connect(lambda: self.show_find_panel(False))
        self.find_info = QLabel("")
        self.find_info.setStyleSheet("color: #8f97a8; font-size: 12px;")
        for w_ in (self.find_edit, b_prev, b_next, self.replace_edit, b_rep, b_all, self.find_case, self.find_info, b_close):
            fl.addWidget(w_, 1 if w_ in (self.find_edit, self.replace_edit) else 0)
        self.find_panel.hide()
        layout.addWidget(self.find_panel)
        sc_formula = QShortcut(QKeySequence("Ctrl+M"), self)
        sc_formula.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_formula.activated.connect(lambda: self.editor.insert_formula_dialog())
        sc_find = QShortcut(QKeySequence("Ctrl+H"), self)
        sc_find.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_find.activated.connect(lambda: self.show_find_panel(True))
        sc_esc = QShortcut(QKeySequence("Esc"), self.find_panel)
        sc_esc.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_esc.activated.connect(lambda: self.show_find_panel(False))

        self.paper_container = QWidget()
        self.paper_container_layout = QHBoxLayout(self.paper_container)
        self.paper_container_layout.setContentsMargins(0, 0, 0, 0)
        self.paper_container_layout.setSpacing(0)

        self.left_spacer = QWidget()
        self.right_spacer = QWidget()

        self.editor = TaggableTextEdit()
        self.editor.setFont(QFont("Georgia", 14))
        self.editor.setPlaceholderText("Börja skriva här... Markera text och klicka på 'Tagga markering'.")
        self.editor.tagClicked.connect(self.tagSelected.emit)
        self.editor.tagRemoved.connect(self.contentChanged.emit)
        self.editor.sendToBoardRequested.connect(self._emit_send_to_board)
        self.editor.textChanged.connect(self.contentChanged.emit)
        self.editor.cursorPositionChanged.connect(self._sync_toolbar)
        self.editor.selectionChanged.connect(self._sync_toolbar)
        self.editor.currentCharFormatChanged.connect(lambda _f: self._sync_toolbar())

        self.paper_container_layout.addWidget(self.left_spacer, 1)
        self.paper_container_layout.addWidget(self.editor, 4)
        self.paper_container_layout.addWidget(self.right_spacer, 1)

        layout.addWidget(self.paper_container)

        self._update_column_width(True)
        self.toggle_paper_theme(True)

    _quiet = False
    QUIET_DIM_DARK = "#596073"
    QUIET_DIM_LIGHT = "#b5b0a5"

    def set_quiet(self, on: bool):
        """Skrivro: övriga stycken dämpas och raden du skriver på hålls nära mitten av fönstret."""
        on = bool(on)
        if on == self._quiet:
            return
        self._quiet = on
        if on:
            self.editor.cursorPositionChanged.connect(self._quiet_update)
            self._quiet_update()
        else:
            try:
                self.editor.cursorPositionChanged.disconnect(self._quiet_update)
            except TypeError:
                pass
            self.editor.setExtraSelections([])

    def _quiet_update(self):
        ed = self.editor
        doc = ed.document()
        blk = ed.textCursor().block()
        start = blk.position()
        end = start + max(0, blk.length() - 1)
        last = max(0, doc.characterCount() - 1)
        color = QColor(self.QUIET_DIM_DARK if ed._is_dark_paper() else self.QUIET_DIM_LIGHT)
        sels = []
        for a, b in ((0, start), (end, last)):
            if b > a:
                sel = QTextEdit.ExtraSelection()
                c = QTextCursor(doc)
                c.setPosition(a)
                c.setPosition(b, QTextCursor.MoveMode.KeepAnchor)
                sel.cursor = c
                fmt = QTextCharFormat()
                fmt.setForeground(color)
                sel.format = fmt
                sels.append(sel)
        ed.setExtraSelections(sels)
        if ed.hasFocus() and QApplication.mouseButtons() == Qt.MouseButton.NoButton:   # skrivmaskinsrullning
            r = ed.cursorRect()
            delta = r.center().y() - ed.viewport().height() // 2
            if abs(delta) > r.height():
                bar = ed.verticalScrollBar()
                bar.setValue(bar.value() + delta)

    def _update_column_width(self, enabled: bool):
        if enabled:
            self.editor.setMinimumWidth(520)
            self.editor.setMaximumWidth(820)
            self.paper_container_layout.setStretchFactor(self.left_spacer, 1)
            self.paper_container_layout.setStretchFactor(self.editor, 4)
            self.paper_container_layout.setStretchFactor(self.right_spacer, 1)
        else:
            self.editor.setMinimumWidth(0)
            self.editor.setMaximumWidth(16777215)
            self.paper_container_layout.setStretchFactor(self.left_spacer, 0)
            self.paper_container_layout.setStretchFactor(self.editor, 1)
            self.paper_container_layout.setStretchFactor(self.right_spacer, 0)

    # ---------- Rubriker ----------
    HEADING_SIZES = {1: 26, 2: 21, 3: 17}

    def apply_heading(self, level: int):
        doc = self.editor.document()
        cur = self.editor.textCursor()
        start, end = cur.selectionStart(), cur.selectionEnd()
        block = doc.findBlock(start)
        edit = QTextCursor(doc)
        edit.beginEditBlock()
        while block.isValid() and block.position() <= max(start, end):
            was_heading = block.blockFormat().headingLevel() > 0
            bc = QTextCursor(block)
            bf = QTextBlockFormat()
            bf.setHeadingLevel(level)
            bc.mergeBlockFormat(bf)
            bc.movePosition(QTextCursor.MoveOperation.StartOfBlock)
            bc.movePosition(QTextCursor.MoveOperation.EndOfBlock, QTextCursor.MoveMode.KeepAnchor)
            cf = QTextCharFormat()
            if level > 0:
                cf.setFontWeight(QFont.Weight.Bold)
                cf.setFontPointSize(self.HEADING_SIZES[level])
                bc.mergeCharFormat(cf)
            elif was_heading:
                cf.setFontWeight(QFont.Weight.Normal)
                cf.setFontPointSize(self.editor.document().defaultFont().pointSizeF() or 14)
                bc.mergeCharFormat(cf)
            block = block.next()
        edit.endEditBlock()
        # skrivstil för fortsatt skrivning på tom rad
        tf = QTextCharFormat()
        tf.setFontWeight(QFont.Weight.Bold if level else QFont.Weight.Normal)
        tf.setFontPointSize(self.HEADING_SIZES.get(level, self.editor.document().defaultFont().pointSizeF() or 14))
        self.editor.mergeCurrentCharFormat(tf)
        self.editor.setFocus()
        self._sync_toolbar()

    def get_headings(self, limit: int = 300) -> list[tuple[int, str, int]]:
        out = []
        block = self.editor.document().begin()
        while block.isValid() and len(out) < limit:
            lvl = block.blockFormat().headingLevel()
            if lvl > 0:
                text = block.text().strip()
                if text:
                    out.append((lvl, text, block.position()))
            block = block.next()
        return out

    # ---------- Sök och ersätt ----------
    def show_find_panel(self, show: bool):
        self.find_panel.setVisible(show)
        if show:
            cur = self.editor.textCursor()
            if cur.hasSelection() and "\u2029" not in cur.selectedText():
                self.find_edit.setText(cur.selectedText())
            self.find_edit.setFocus()
            self.find_edit.selectAll()
        else:
            self.editor.setFocus()

    def _find_flags(self, backwards: bool):
        flags = QTextDocument.FindFlag(0)
        if self.find_case.isChecked():
            flags |= QTextDocument.FindFlag.FindCaseSensitively
        if backwards:
            flags |= QTextDocument.FindFlag.FindBackward
        return flags

    def find_in_text(self, backwards: bool = False) -> bool:
        q = self.find_edit.text()
        if not q:
            return False
        doc = self.editor.document()
        cur = self.editor.textCursor()
        found = doc.find(q, cur, self._find_flags(backwards))
        if found.isNull():
            wrap = QTextCursor(doc)
            wrap.movePosition(QTextCursor.MoveOperation.End if backwards else QTextCursor.MoveOperation.Start)
            found = doc.find(q, wrap, self._find_flags(backwards))
        if found.isNull():
            self.find_info.setText("Inga träffar")
            return False
        self.editor.setTextCursor(found)
        self.editor.ensureCursorVisible()
        self.find_info.setText("")
        return True

    def replace_current(self):
        q = self.find_edit.text()
        if not q:
            return
        cur = self.editor.textCursor()
        sel = cur.selectedText()
        same = sel == q if self.find_case.isChecked() else sel.lower() == q.lower()
        if cur.hasSelection() and same:
            cur.insertText(self.replace_edit.text())
        self.find_in_text(False)

    def replace_all(self) -> int:
        q = self.find_edit.text()
        if not q:
            return 0
        doc = self.editor.document()
        cur = QTextCursor(doc)
        cur.beginEditBlock()
        count = 0
        pos_cursor = QTextCursor(doc)
        while True:
            found = doc.find(q, pos_cursor, self._find_flags(False))
            if found.isNull():
                break
            found.insertText(self.replace_edit.text())
            pos_cursor = found
            count += 1
        cur.endEditBlock()
        self.find_info.setText(f"{count} ersatta")
        return count

    # ---------- Ordmål ----------
    def set_word_goal(self, goal: int):
        self.word_goal = max(0, int(goal))
        self.contentChanged.emit()

    # ---------- Skicka till tavla ----------
    def _emit_send_to_board(self):
        cur = self.editor.textCursor()
        if not cur.hasSelection():
            return
        text = cur.selectedText().replace("\u2029", "\n").replace("\u2028", "\n").strip()
        if not text:
            return
        tags = self.editor.get_tags_at_cursor(cur)
        self.sendToBoard.emit({
            "text": text, "tags": tags,
            "source": {"kind": "editor", "uid": self.uid, "title": self.doc_title,
                       "position": cur.selectionStart(), "length": cur.selectionEnd() - cur.selectionStart()},
        })

    # ---------- Stavningskontroll (valfri, kräver pyenchant + svensk ordlista) ----------
    @staticmethod
    def spellcheck_available() -> bool:
        try:
            import enchant
            return enchant.dict_exists("sv_SE") or enchant.dict_exists("sv")
        except Exception:
            return False

    def set_spellcheck(self, enabled: bool) -> bool:
        if not enabled:
            if self._spell is not None:
                self._spell.setDocument(None)
                self._spell = None
            return True
        if not self.spellcheck_available():
            return False
        import enchant
        lang = "sv_SE" if enchant.dict_exists("sv_SE") else "sv"
        self._spell = _SpellHighlighter(self.editor.document(), enchant.Dict(lang))
        return True

    def get_stats(self) -> tuple[int, int]:
        text = self.editor.toPlainText()
        return len(text.split()), len(text)

    def _merge_fmt(self, font_family=None, font_size=None):
        fmt = QTextCharFormat()
        if font_family:
            fmt.setFontFamilies([font_family])
        if font_size:
            fmt.setFontPointSize(font_size)
        self.editor.mergeCurrentCharFormat(fmt)

    def _on_font_family_picked(self, font: QFont):
        if self._syncing_toolbar or not font.family():
            return
        self._merge_fmt(font_family=font.family())
        self.editor.setFocus()

    def _on_font_size_picked(self, size: int):
        if self._syncing_toolbar or size <= self.SIZE_MIXED:
            return
        self._merge_fmt(font_size=size)

    def _toggle_style(self, prop: str, checked: bool):
        fmt = QTextCharFormat()
        if prop == "bold":
            fmt.setFontWeight(QFont.Weight.Bold if checked else QFont.Weight.Normal)
        elif prop == "italic":
            fmt.setFontItalic(checked)
        elif prop == "underline":
            style = (QTextCharFormat.UnderlineStyle.SingleUnderline if checked
                     else QTextCharFormat.UnderlineStyle.NoUnderline)
            cursor = self.editor.textCursor()
            if cursor.hasSelection():
                # Taggad text har prickad understrykning – rör den inte.
                self._apply_underline_skipping_tags(cursor, style)
                self.editor.setFocus()
                self._sync_toolbar()
                return
            fmt.setUnderlineStyle(style)
        self.editor.mergeCurrentCharFormat(fmt)
        self.editor.setFocus()

    def _apply_underline_skipping_tags(self, cursor: QTextCursor, style):
        doc = self.editor.document()
        start, end = cursor.selectionStart(), cursor.selectionEnd()
        spans = []
        block = doc.findBlock(start)
        while block.isValid() and block.position() < end:
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    fs, fe = max(frag.position(), start), min(frag.position() + frag.length(), end)
                    if fe > fs and not _parse_tags(frag.charFormat().property(TAG_PROPERTY)):
                        spans.append((fs, fe))
                it += 1
            block = block.next()
        fmt = QTextCharFormat()
        fmt.setUnderlineStyle(style)
        edit = QTextCursor(doc)
        edit.beginEditBlock()
        for fs, fe in spans:
            edit.setPosition(fs)
            edit.setPosition(fe, QTextCursor.MoveMode.KeepAnchor)
            edit.mergeCharFormat(fmt)
        edit.endEditBlock()

    # ---------- Verktygsfältet speglar markeringens formatering ----------
    _syncing_toolbar = False

    def _fmt_attrs(self, fmt: QTextCharFormat, base: QFont) -> tuple:
        # OBS: fontFamilies()/fontFamily() kraschar i vissa PyQt6-versioner – använd hasProperty + font().
        if fmt.hasProperty(QTextFormat.Property.FontFamilies):
            family = fmt.font().family()
        else:
            family = base.family()
        size = fmt.fontPointSize()
        if size <= 0:
            size = base.pointSizeF() if base.pointSizeF() > 0 else 12.0
        return (
            family,
            int(round(size)),
            fmt.fontWeight() >= 600,
            bool(fmt.fontItalic()),
            fmt.underlineStyle() == QTextCharFormat.UnderlineStyle.SingleUnderline,
        )

    def _selection_attrs(self) -> list[tuple]:
        base = self.editor.document().defaultFont()
        cursor = self.editor.textCursor()
        if not cursor.hasSelection():
            return [self._fmt_attrs(self.editor.currentCharFormat(), base)]
        start, end = cursor.selectionStart(), cursor.selectionEnd()
        doc = self.editor.document()
        found: list[tuple] = []
        block = doc.findBlock(start)
        while block.isValid() and block.position() < end:
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    f_start = frag.position()
                    if f_start + frag.length() > start and f_start < end:
                        cf = frag.charFormat()
                        if not cf.isImageFormat():
                            attrs = self._fmt_attrs(cf, base)
                            if attrs not in found:
                                found.append(attrs)
                                if len(found) > 12:
                                    return found
                it += 1
            block = block.next()
        return found or [self._fmt_attrs(cursor.charFormat(), base)]

    def _sync_toolbar(self):
        if self._syncing_toolbar or not hasattr(self, "style_buttons"):
            return
        attrs = self._selection_attrs()
        families = {a[0] for a in attrs}
        sizes = {a[1] for a in attrs}
        self._syncing_toolbar = True
        try:
            self.font_box.blockSignals(True)
            if len(families) == 1:
                self.font_box.setCurrentFont(QFont(next(iter(families))))
            else:
                self.font_box.setCurrentIndex(-1)
            self.font_box.blockSignals(False)

            self.size_box.blockSignals(True)
            if len(sizes) == 1:
                self.size_box.setValue(max(self.SIZE_MIXED + 1, min(96, next(iter(sizes)))))
            else:
                self.size_box.setValue(self.SIZE_MIXED)
            self.size_box.blockSignals(False)

            lvl = min(3, max(0, self.editor.textCursor().blockFormat().headingLevel()))
            self.heading_box.setCurrentIndex(lvl)

            for idx, prop in ((2, "bold"), (3, "italic"), (4, "underline")):
                values = {a[idx] for a in attrs}
                btn = self.style_buttons[prop]
                btn.blockSignals(True)
                btn.setChecked(values == {True})
                btn.setToolTip("Blandad formatering i markeringen" if len(values) > 1 else "")
                btn.blockSignals(False)
        finally:
            self._syncing_toolbar = False

    def _build_tag_format(self, tags: list[str]) -> QTextCharFormat:
        fmt = QTextCharFormat()
        if tags:
            color = get_tag_color(tags[0])
            bg = QColor(color)
            bg.setAlpha(40)
            fmt.setProperty(TAG_PROPERTY, ",".join(tags))
            fmt.setUnderlineStyle(QTextCharFormat.UnderlineStyle.DotLine)
            fmt.setUnderlineColor(color)
            fmt.setBackground(bg)
        else:
            fmt.setProperty(TAG_PROPERTY, "")
            fmt.setUnderlineStyle(QTextCharFormat.UnderlineStyle.NoUnderline)
            fmt.setBackground(QColor(0, 0, 0, 0))
        return fmt

    def tag_selection(self):
        cursor = self.editor.textCursor()
        if not cursor.hasSelection():
            QMessageBox.information(self, "Ingen markering", "Markera ett ord eller en mening först.")
            return

        existing = self.editor.get_tags_at_cursor(cursor)
        new_tags = ask_tags(
            self, "Hantera taggar",
            "Taggar separerade med kommatecken (lämna tomt för att rensa):", existing
        )
        if new_tags is None:
            return
        if new_tags:
            cursor.mergeCharFormat(self._build_tag_format(new_tags))
        else:
            self.editor.clear_tags_in_cursor(cursor)
        self.contentChanged.emit()

    def replace_tag(self, old: str, new: str | None = None) -> int:
        """Byter namn på (eller tar bort, om new=None) en tagg överallt i dokumentet."""
        doc = self.editor.document()
        spans = []
        block = doc.begin()
        while block.isValid():
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    tags = _parse_tags(frag.charFormat().property(TAG_PROPERTY))
                    if old in tags:
                        spans.append((frag.position(), frag.length(), tags))
                it += 1
            block = block.next()
        if not spans:
            return 0
        cur = QTextCursor(doc)
        cur.beginEditBlock()
        for pos, length, tags in spans:
            new_tags = _replace_in_list(tags, old, new)
            cur.setPosition(pos)
            cur.setPosition(pos + length, QTextCursor.MoveMode.KeepAnchor)
            if new_tags:
                cur.mergeCharFormat(self._build_tag_format(new_tags))
            else:
                self.editor.clear_tags_in_cursor(cur)
        cur.endEditBlock()
        self.contentChanged.emit()
        return len(spans)

    def remove_tags_from_selection(self):
        cursor = self.editor.textCursor()
        if not cursor.hasSelection():
            QMessageBox.information(self, "Ingen markering", "Markera den taggade text du vill rensa taggar från.")
            return
        self.editor.clear_tags_in_cursor(cursor)

    def get_all_tagged_segments(self) -> list[dict]:
        results = []
        block = self.editor.document().begin()
        doc_title = self.doc_title

        while block.isValid():
            block_context = block.text().strip()
            block_merged: list[dict] = []
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    tags = _parse_tags(frag.charFormat().property(TAG_PROPERTY))
                    if tags:
                        f_pos = frag.position()
                        f_len = frag.length()
                        if (
                            block_merged
                            and block_merged[-1]["tags"] == tags
                            and block_merged[-1]["position"] + block_merged[-1]["length"] == f_pos
                        ):
                            block_merged[-1]["text"] += frag.text()
                            block_merged[-1]["length"] += f_len
                        else:
                            block_merged.append({
                                "tags": tags,
                                "text": frag.text(),
                                "position": f_pos,
                                "length": f_len,
                                "context": block_context,
                                "doc_title": doc_title
                            })
                it += 1
            results.extend(block_merged)
            block = block.next()

        return results

    def search_text(self, query: str) -> list[dict]:
        q = query.strip().lower()
        if not q:
            return []

        matches = []
        block = self.editor.document().begin()
        q_len = len(q)
        doc_title = self.doc_title

        while block.isValid():
            block_text = block.text()
            lower_text = block_text.lower()
            start_idx = 0
            b_pos = block.position()
            t_len = len(block_text)
            while True:
                found_at = lower_text.find(q, start_idx)
                if found_at == -1:
                    break
                snippet_start = max(0, found_at - 35)
                snippet_end = min(t_len, found_at + q_len + 35)
                prefix = "…" if snippet_start > 0 else ""
                suffix = "…" if snippet_end < t_len else ""
                matches.append({
                    "position": b_pos + found_at,
                    "length": q_len,
                    "snippet": f"{prefix}{block_text[snippet_start:snippet_end]}{suffix}".strip(),
                    "context": block_text.strip(),
                    "doc_title": doc_title
                })
                start_idx = found_at + max(1, q_len)
            block = block.next()

        return matches

    def jump_to_position(self, pos: int, length: int):
        max_pos = max(0, self.editor.document().characterCount() - 1)
        safe_pos = min(max(0, pos), max_pos)
        safe_end = min(safe_pos + max(0, length), max_pos)
        cursor = self.editor.textCursor()
        cursor.setPosition(safe_pos)
        cursor.setPosition(safe_end, QTextCursor.MoveMode.KeepAnchor)
        self.editor.setTextCursor(cursor)
        self.editor.ensureCursorVisible()
        self.editor.setFocus()

    def toggle_paper_theme(self, is_dark: bool):
        if is_dark:
            outer_bg, bg, fg, border = "#121417", "#181b20", "#e2e6ed", "#2b303a"
        else:
            outer_bg, bg, fg, border = "#e6e3dc", "#faf8f4", "#1b1d21", "#d4cfc5"
        self.editor.math_color = fg
        self.editor.refresh_math_images()
        self.paper_container.setStyleSheet(f"background-color: {outer_bg}; border-radius: 4px;")
        self.editor.setStyleSheet(
            f"QTextEdit {{ background-color: {bg}; color: {fg}; border: 1px solid {border}; border-radius: 4px; "
            f"padding: 36px 42px; font-family: 'Georgia'; font-size: 14pt; }}"
        )

    def _collect_images(self) -> dict[str, str]:
        """Alla inklistrade bilder i dokumentet som förlustfri PNG (Base64)."""
        images: dict[str, str] = {}
        block = self.editor.document().begin()
        while block.isValid():
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid() and frag.charFormat().isImageFormat():
                    name = frag.charFormat().toImageFormat().name()
                    if name and name not in images:
                        img = self.editor.image_original(name)
                        if img is not None and not img.isNull():
                            images[name] = _asset_or_b64(("eimg", self.uid, name), ".png",
                                                         lambda im=img: _png_bytes(im))
                it += 1
            block = block.next()
        return images

    def get_data(self) -> dict:
        return {
            "title": self.doc_title,
            "uid": self.uid,
            "word_goal": self.word_goal,
            "html": self.editor.toHtml(),
            "images": self._collect_images(),
            "paper_dark": self.paper_dark_toggle.isChecked(),
            "reading_column": self.reading_column_toggle.isChecked(),
            "tagged_segments": self.get_all_tagged_segments()
        }

    def load_data(self, data: dict):
        self.doc_title = data.get("title", self.doc_title)
        self.uid = data.get("uid") or self.uid
        try:
            self.word_goal = max(0, int(data.get("word_goal", 0)))
        except (TypeError, ValueError):
            self.word_goal = 0
        self.editor.blockSignals(True)
        self.editor.document().clear()
        for name, b64 in (data.get("images") or {}).items():
            try:
                img = QImage.fromData(base64.b64decode(b64), "PNG")
            except Exception:
                continue
            if not img.isNull():
                self.editor.document().addResource(
                    QTextDocument.ResourceType.ImageResource, QUrl(name), img)
        self.editor.setHtml(data.get("html", ""))
        self.paper_dark_toggle.setChecked(data.get("paper_dark", True))
        self.reading_column_toggle.setChecked(data.get("reading_column", True))
        self.editor.refresh_math_images()

        doc_len = max(0, self.editor.document().characterCount() - 1)
        cursor = self.editor.textCursor()
        for seg in data.get("tagged_segments", []):
            pos = min(max(0, int(seg.get("position", 0))), doc_len)
            length = min(max(0, int(seg.get("length", 0))), doc_len - pos)
            if length > 0 and seg.get("tags"):
                cursor.setPosition(pos)
                cursor.setPosition(pos + length, QTextCursor.MoveMode.KeepAnchor)
                cursor.mergeCharFormat(self._build_tag_format(seg["tags"]))

        self.editor.blockSignals(False)
        self._sync_toolbar()

    def save_text_file(self):
        path, _ = QFileDialog.getSaveFileName(self, "Spara text separat", "", "Formaterad text (*.html);;Ren text (*.txt)")
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.editor.toPlainText() if path.lower().endswith(".txt") else self.editor.toHtml())
        except Exception as e:
            QMessageBox.critical(self, "Fel vid sparning", f"Kunde inte spara filen: {e}")

    def open_text_file(self):
        path, _ = QFileDialog.getOpenFileName(self, "Öppna textfil", "", "Textfiler (*.html *.txt);;Alla filer (*)")
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()
                self.editor.setPlainText(content) if path.lower().endswith(".txt") else self.editor.setHtml(content)
        except Exception as e:
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte öppna filen: {e}")


# =====================================================================
# ANSLAGSTAVLA-FLIK
# =====================================================================

# Djupordning på tavlan. Varje typ ligger i ett eget "lager" så att ramar alltid ligger under
# trådar, trådar under ritningar och ritningar under lappar/bilder, men inom lagret kan man
# flytta fram och bak. Lagrets z-värden hålls inom ett band som inte når nästa lager.
Z_LAYER_BANDS = {0: (0.1, 0.8), 1: (1.1, 0.8), 2: (2.0, 0.9)}   # lager: (start, spann)


def z_layer_of(item):
    if isinstance(item, GroupFrame):
        return 0
    if isinstance(item, DrawItem):
        return 1
    if isinstance(item, (NoteCard, ImageCard, TimelineItem)):
        return 2
    return None


def z_for_rank(layer: int, rank: int, count: int) -> float:
    start, span = Z_LAYER_BANDS[layer]
    return start + span * (rank + 1) / (count + 1)


def _apply_saved_z(item, data: dict):
    """Läser sparad z (om den finns och ligger i lagrets band); annars behålls standardvärdet."""
    layer = z_layer_of(item)
    try:
        z = float(data.get("z"))
    except (TypeError, ValueError):
        return
    if layer is None:
        return
    start, span = Z_LAYER_BANDS[layer]
    if start <= z <= start + span:
        item.setZValue(z)


class ZOrderCommand(QUndoCommand):
    """Ändrar djupordningen. Lagrar hela ordningen per lager, inte råa z-värden, så att ångra
    fungerar även om värdena omnumrerats emellan."""

    def __init__(self, view, changes: list, label="Ändra ordning"):
        super().__init__(label)
        self.view = view
        self.changes = changes          # [(layer, före, efter)]

    def redo(self):
        for layer, _before, after in self.changes:
            self.view.apply_layer_order(layer, after)
        self.view.notify_board_changed()

    def undo(self):
        for layer, before, _after in self.changes:
            self.view.apply_layer_order(layer, before)
        self.view.notify_board_changed()


class AddNodeCommand(QUndoCommand):
    def __init__(self, view, node, label="Lägg till kort"):
        super().__init__(label)
        self.view = view
        self.node = node
        self._fresh = True

    def redo(self):
        scene = self.view.scene()
        if self.node.scene() != scene:
            scene.addItem(self.node)
        if self._fresh:                 # nya objekt hamnar överst i sitt lager (ångra/gör om behåller läget)
            self._fresh = False
            self.view.place_on_top([self.node])
        self.view.register_item(self.node)
        for line in getattr(self.node, "lines", []):
            if line.scene() != scene:
                scene.addItem(line)
            if line not in line.item1.lines:
                line.item1.lines.append(line)
            if line not in line.item2.lines:
                line.item2.lines.append(line)
            self.view.recalculate_pair_offsets(line.item1, line.item2)
        self.view.ensure_scene_bounds()
        self.view.notify_board_changed()

    def undo(self):
        scene = self.view.scene()
        for line in list(getattr(self.node, "lines", [])):
            if line.scene() == scene:
                scene.removeItem(line)
            if line in line.item1.lines:
                line.item1.lines.remove(line)
            if line in line.item2.lines:
                line.item2.lines.remove(line)
            self.view.recalculate_pair_offsets(line.item1, line.item2)
        if self.node.scene() == scene:
            scene.removeItem(self.node)
        self.view.unregister_item(self.node)
        self.view.notify_board_changed()


class AddPasteCommand(QUndoCommand):
    def __init__(self, view, items_to_add, lines_to_add):
        super().__init__("Klistra in på tavla")
        self.view = view
        self.items = list(items_to_add)
        self.lines = list(lines_to_add)
        self._fresh = True

    def redo(self):
        scene = self.view.scene()
        scene.clearSelection()
        for it in self.items:
            if it.scene() != scene:
                scene.addItem(it)
            self.view.register_item(it)
            it.setSelected(True)
        if self._fresh:
            self._fresh = False
            self.view.place_on_top(sorted(self.items, key=lambda i: i.zValue()))
        for line in self.lines:
            if line.scene() != scene:
                scene.addItem(line)
            if line not in line.item1.lines:
                line.item1.lines.append(line)
            if line not in line.item2.lines:
                line.item2.lines.append(line)
            self.view.recalculate_pair_offsets(line.item1, line.item2)
        self.view.ensure_scene_bounds()
        self.view.notify_board_changed()

    def undo(self):
        scene = self.view.scene()
        affected = set()
        for line in self.lines:
            if line.scene() == scene:
                scene.removeItem(line)
            if line in line.item1.lines:
                line.item1.lines.remove(line)
            if line in line.item2.lines:
                line.item2.lines.remove(line)
            affected.add((line.item1, line.item2))
        for it in self.items:
            if it.scene() == scene:
                scene.removeItem(it)
            self.view.unregister_item(it)
        for c1, c2 in affected:
            self.view.recalculate_pair_offsets(c1, c2)
        self.view.notify_board_changed()


class ReduceImagesCommand(QUndoCommand):
    """Minskar upplösningen på bildkort (ångringsbart). Visningsstorleken på tavlan ändras inte."""

    def __init__(self, view, cards, max_side: int):
        super().__init__("Minska bildupplösning")
        self.view = view
        self.entries = []
        for card in cards:
            w, h = card.full_size()
            if max(w, h) <= max_side or card.gif_bytes is not None or card.latex or card.text_src is not None:
                continue
            old_png = card.png_bytes()
            old_scale = card.scale()
            src = card.pixmap()
            new_pm = src.scaled(max_side, max_side, Qt.AspectRatioMode.KeepAspectRatio,
                                Qt.TransformationMode.SmoothTransformation)
            new_scale = old_scale * w / max(1, new_pm.width())
            self.entries.append((card, old_png, old_scale, new_pm, new_scale))

    def is_empty(self) -> bool:
        return not self.entries

    def _refresh(self, card):
        for line in card.lines:
            line.update_position()
        card.update()

    def redo(self):
        for card, _old, _os, new_pm, new_scale in self.entries:
            card._set_content(new_pm, None)
            card.setScale(new_scale)
            self._refresh(card)
        self.view.notify_board_changed()

    def undo(self):
        for card, old_png, old_scale, _pm, _ns in self.entries:
            card._set_content(None, old_png)
            card.setScale(old_scale)
            self._refresh(card)
        self.view.notify_board_changed()


class EditFormulaCommand(QUndoCommand):
    def __init__(self, view, card, new_png: bytes, new_latex: str, new_bg: str = "", new_fg: str = "",
                 attr: str = "latex"):
        super().__init__("Ändra text" if attr == "text_src" else "Ändra formel")
        self.view, self.card = view, card
        self.attr = attr
        self.old_png, self.old_latex, self.old_bg, self.old_fg = card.png_bytes(), getattr(card, attr), card.latex_bg, card.latex_fg
        self.new_png, self.new_latex = new_png, new_latex
        self.new_bg, self.new_fg = normalize_math_bg(new_bg), normalize_math_fg(new_fg)

    def _apply(self, png, latex, bg, fg):
        self.card._set_content(None, png)
        setattr(self.card, self.attr, latex)
        self.card.latex_bg = bg
        self.card.latex_fg = fg
        for line in self.card.lines:
            line.update_position()
        self.card.update()
        self.view.notify_board_changed()

    def redo(self):
        self._apply(self.new_png, self.new_latex, self.new_bg, self.new_fg)

    def undo(self):
        self._apply(self.old_png, self.old_latex, self.old_bg, self.old_fg)


class RestyleLinesCommand(QUndoCommand):
    """Ändrar färg, stil och/eller pilar på markerade trådar (ångringsbart). None = oförändrat."""

    def __init__(self, view, lines, color=None, pen_style=None, arrow_mode=None):
        super().__init__("Ändra tråd")
        self.view = view
        self.entries = []
        for ln in lines:
            old = (QColor(ln.color), ln.pen_style, ln.arrow_mode)
            new = (QColor(color) if color is not None else QColor(ln.color),
                   pen_style if pen_style is not None else ln.pen_style,
                   arrow_mode if arrow_mode is not None else ln.arrow_mode)
            if old != new:
                self.entries.append((ln, old, new))

    def is_empty(self) -> bool:
        return not self.entries

    def redo(self):
        for ln, _old, new in self.entries:
            ln.apply_style(*new)
        self.view.notify_board_changed()

    def undo(self):
        for ln, old, _new in self.entries:
            ln.apply_style(*old)
        self.view.notify_board_changed()


class LinkChangeCommand(QUndoCommand):
    """Skapa/ta bort/flytta en länk (ångringsbart). Lagrar länktillståndet före och efter för de lappar det gäller."""

    def __init__(self, mgr, before: dict, after: dict, label: str):
        super().__init__(label)
        self.mgr, self.before, self.after = mgr, before, after

    def redo(self):
        self.mgr.apply(self.after)

    def undo(self):
        self.mgr.apply(self.before)


class ResizeNoteCommand(QUndoCommand):
    def __init__(self, view, note, old_w: float, old_h: float, new_w: float, new_h: float):
        super().__init__("Ändra storlek på lapp")
        self.view, self.note = view, note
        self.old = (float(old_w), float(old_h))
        self.new = (float(new_w), float(new_h))

    def redo(self):
        self.note.set_size(*self.new)
        self.view.notify_board_changed()

    def undo(self):
        self.note.set_size(*self.old)
        self.view.notify_board_changed()


class ResizeImageCommand(QUndoCommand):
    """Ändrar visningsstorlek på ett bildkort. För formelkort ritas bilden om i rätt storlek så att den förblir skarp."""

    def __init__(self, view, card, old_scale, new_scale, old_png=None, new_png=None, old_pt=None, new_pt=None):
        super().__init__("Ändra storlek på bild")
        self.view, self.card = view, card
        self.old_scale, self.new_scale = float(old_scale), float(new_scale)
        self.old_png, self.new_png = old_png, new_png
        self.old_pt, self.new_pt = old_pt, new_pt

    def _apply(self, scale, png, pt):
        if png is not None:
            self.card._set_content(None, png)
        if pt is not None:
            self.card.latex_pt = pt
        self.card.set_display_scale(scale)
        self.view.notify_board_changed()

    def redo(self):
        self._apply(self.new_scale, self.new_png, self.new_pt)

    def undo(self):
        self._apply(self.old_scale, self.old_png, self.old_pt)


class RemoveItemsCommand(QUndoCommand):
    def __init__(self, view, nodes, lines):
        super().__init__("Ta bort objekt")
        self.view = view
        self.nodes = list(nodes)
        all_lines = set(lines)
        for n in self.nodes:
            for l in getattr(n, "lines", []):
                all_lines.add(l)
        self.lines = list(all_lines)

    def redo(self):
        scene = self.view.scene()
        self._link_rec = {}
        affected_pairs = set()
        for line in self.lines:
            if line.scene() == scene:
                scene.removeItem(line)
            if line in line.item1.lines:
                line.item1.lines.remove(line)
            if line in line.item2.lines:
                line.item2.lines.remove(line)
            affected_pairs.add((line.item1, line.item2))

        for node in self.nodes:
            if node.scene() == scene:
                scene.removeItem(node)
            self.view.unregister_item(node)

        for c1, c2 in affected_pairs:
            self.view.recalculate_pair_offsets(c1, c2)
        if self.view.link_mgr is not None and any(isinstance(n, NoteCard) for n in self.nodes):
            self._link_rec = self.view.link_mgr.prune(record=True)     # länkar till borttagna lappar tas bort
        self.view.notify_board_changed()

    def undo(self):
        scene = self.view.scene()
        for node in self.nodes:
            if node.scene() != scene:
                scene.addItem(node)
            self.view.register_item(node)
        if self.view.link_mgr is not None and getattr(self, "_link_rec", None):
            self.view.link_mgr.apply(self._link_rec)                   # ...och kommer tillbaka vid ångra

        affected_pairs = set()
        for line in self.lines:
            if line.scene() != scene:
                scene.addItem(line)
            if line not in line.item1.lines:
                line.item1.lines.append(line)
            if line not in line.item2.lines:
                line.item2.lines.append(line)
            affected_pairs.add((line.item1, line.item2))

        for c1, c2 in affected_pairs:
            self.view.recalculate_pair_offsets(c1, c2)
        self.view.notify_board_changed()


class MoveNodesCommand(QUndoCommand):
    def __init__(self, moves, label="Flytta kort"):
        super().__init__(label)
        self.moves = [(node, QPointF(old_p), QPointF(new_p)) for node, old_p, new_p in moves]

    def redo(self):
        for node, _, new_pos in self.moves:
            node.setPos(new_pos)
            for line in getattr(node, "lines", []):
                line.update_position()
        if self.moves and self.moves[0][0].scene():
            for v in self.moves[0][0].scene().views():
                if isinstance(v, CorkboardView):
                    v.ensure_scene_bounds()

    def undo(self):
        for node, old_pos, _ in self.moves:
            node.setPos(old_pos)
            for line in getattr(node, "lines", []):
                line.update_position()


class ResizeFrameCommand(QUndoCommand):
    def __init__(self, frame, old_pos: QPointF, old_w: float, old_h: float, new_pos: QPointF, new_w: float, new_h: float):
        super().__init__("Ändra storlek på ram")
        self.frame = frame
        self.old_pos = QPointF(old_pos)
        self.old_w = float(old_w)
        self.old_h = float(old_h)
        self.new_pos = QPointF(new_pos)
        self.new_w = float(new_w)
        self.new_h = float(new_h)

    def redo(self):
        self.frame.setPos(self.new_pos)
        self.frame.set_size(self.new_w, self.new_h)
        for line in getattr(self.frame, "lines", []):
            line.update_position()
        if self.frame.scene() and self.frame.scene().views():
            for v in self.frame.scene().views():
                if isinstance(v, CorkboardView):
                    v.notify_board_changed()

    def undo(self):
        self.frame.setPos(self.old_pos)
        self.frame.set_size(self.old_w, self.old_h)
        for line in getattr(self.frame, "lines", []):
            line.update_position()
        if self.frame.scene() and self.frame.scene().views():
            for v in self.frame.scene().views():
                if isinstance(v, CorkboardView):
                    v.notify_board_changed()


class AddLineCommand(QUndoCommand):
    def __init__(self, view, line):
        super().__init__("Lägg till tråd")
        self.view = view
        self.line = line

    def redo(self):
        if self.line.scene() != self.view.scene():
            self.view.scene().addItem(self.line)
        if self.line not in self.line.item1.lines:
            self.line.item1.lines.append(self.line)
        if self.line not in self.line.item2.lines:
            self.line.item2.lines.append(self.line)
        self.view.recalculate_pair_offsets(self.line.item1, self.line.item2)

    def undo(self):
        if self.line.scene() == self.view.scene():
            self.view.scene().removeItem(self.line)
        if self.line in self.line.item1.lines:
            self.line.item1.lines.remove(self.line)
        if self.line in self.line.item2.lines:
            self.line.item2.lines.remove(self.line)
        self.view.recalculate_pair_offsets(self.line.item1, self.line.item2)


def full_scene_rect(item) -> QRectF:
    """Hela objektets yta i scenen, inklusive barn (tidslinjens ticks och textrutor)."""
    r = item.sceneBoundingRect()
    if isinstance(item, TimelineItem):
        for t in item.ticks:
            r = r.united(t.sceneBoundingRect())
    return r


def _conn_rect(item) -> QRectF:
    """Där en tråd fäster: objektets egen anslutningsrektangel (tidslinjens ticks) eller hela kortet."""
    f = getattr(item, "connection_rect", None)
    return f() if callable(f) else item.sceneBoundingRect()


class ConnectionLine(QGraphicsPathItem):
    def __init__(self, item1, item2, color="#e05a47", pen_style=Qt.PenStyle.SolidLine, arrow_mode="none"):
        super().__init__()
        self.item1 = item1
        self.item2 = item2
        self.color = QColor(color)
        self.pen_style = pen_style
        self.arrow_mode = arrow_mode
        self.curve_offset = 0.0

        pen = QPen(self.color, 2.2, self.pen_style)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        self.setPen(pen)
        self.setZValue(1)
        self.setFlag(QGraphicsItem.GraphicsItemFlag.ItemIsSelectable, True)
        self.update_position()

    def apply_style(self, color, pen_style, arrow_mode):
        self.color = QColor(color)
        self.pen_style = pen_style
        self.arrow_mode = arrow_mode
        pen = QPen(self.color, 2.2, self.pen_style)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        self.setPen(pen)
        self.update_position()
        self.update()

    def _get_rect_edge_point(self, rect: QRectF, target_point: QPointF) -> QPointF:
        center = rect.center()
        dx = target_point.x() - center.x()
        dy = target_point.y() - center.y()
        if dx == 0.0 and dy == 0.0:
            return center

        half_w = rect.width() / 2.0
        half_h = rect.height() / 2.0

        scale_x = half_w / abs(dx) if dx != 0.0 else float("inf")
        scale_y = half_h / abs(dy) if dy != 0.0 else float("inf")
        scale = min(scale_x, scale_y)

        return QPointF(center.x() + dx * scale, center.y() + dy * scale)

    def _build_arrow_head(self, tip_point: QPointF, from_point: QPointF, size: float = 12.0) -> QPolygonF:
        angle = math.atan2(tip_point.y() - from_point.y(), tip_point.x() - from_point.x())
        p1 = tip_point - QPointF(math.cos(angle - math.pi / 6) * size, math.sin(angle - math.pi / 6) * size)
        p2 = tip_point - QPointF(math.cos(angle + math.pi / 6) * size, math.sin(angle + math.pi / 6) * size)
        return QPolygonF([tip_point, p1, p2])

    def _ref_points(self, c1: QPointF, c2: QPointF) -> tuple[QPointF, QPointF]:
        if abs(self.curve_offset) < 1.0:
            return c1, c2
        mid = (c1 + c2) * 0.5
        dx = c2.x() - c1.x()
        dy = c2.y() - c1.y()
        length = math.hypot(dx, dy) or 1.0
        ctrl = QPointF(mid.x() + (-dy / length) * self.curve_offset, mid.y() + (dx / length) * self.curve_offset)
        return ctrl, ctrl

    def update_position(self):
        if not self.item1 or not self.item2:
            return
        c1 = _conn_rect(self.item1).center()
        c2 = _conn_rect(self.item2).center()
        path = QPainterPath()
        path.moveTo(c1)

        if abs(self.curve_offset) < 1.0:
            path.lineTo(c2)
            ref2, ref1 = c1, c2
        else:
            ctrl, _ = self._ref_points(c1, c2)
            path.quadTo(ctrl, c2)
            ref2, ref1 = ctrl, ctrl

        if self.arrow_mode in ("single", "double"):
            edge2 = self._get_rect_edge_point(_conn_rect(self.item2), ref2)
            path.addPolygon(self._build_arrow_head(edge2, ref2))

        if self.arrow_mode == "double":
            edge1 = self._get_rect_edge_point(_conn_rect(self.item1), ref1)
            path.addPolygon(self._build_arrow_head(edge1, ref1))

        self.setPath(path)

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        pen = QPen(self.pen())
        if self.isSelected():
            pen.setWidthF(3.4)
        painter.setPen(pen)
        painter.drawPath(self.path())

        if self.arrow_mode != "none":
            painter.save()
            painter.setPen(QPen(self.color, 1.5, Qt.PenStyle.SolidLine))
            painter.setBrush(QBrush(self.color))

            c1 = _conn_rect(self.item1).center()
            c2 = _conn_rect(self.item2).center()
            ref2, ref1 = self._ref_points(c1, c2)

            if self.arrow_mode in ("single", "double"):
                edge2 = self._get_rect_edge_point(_conn_rect(self.item2), ref2)
                painter.drawPolygon(self._build_arrow_head(edge2, ref2))
            if self.arrow_mode == "double":
                edge1 = self._get_rect_edge_point(_conn_rect(self.item1), ref1)
                painter.drawPolygon(self._build_arrow_head(edge1, ref1))
            painter.restore()

    def shape(self):
        stroker = QPainterPathStroker()
        stroker.setWidth(14.0)
        return stroker.createStroke(self.path())


class GroupFrame(QGraphicsObject):
    """Namngiven ram/grupp som kan innehålla, flytta, storleksändra och kopplas med trådar."""
    MIN_W = 180.0
    MIN_H = 140.0
    HANDLE_SIZE = 14.0

    def __init__(self, title="Grupp", width=420.0, height=300.0, border_color="#5b8def", group_id=None):
        super().__init__()
        self.group_id = group_id or str(uuid.uuid4())
        self.title = title or "Grupp"
        self.width = max(self.MIN_W, float(width))
        self.height = max(self.MIN_H, float(height))
        self.border_color = QColor(border_color)
        self.lines = []
        self.setZValue(0.5)
        self.setAcceptHoverEvents(True)
        self.setFlags(
            QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self._resize_mode = None
        self._resize_start_scene = None
        self._resize_start_pos = None
        self._resize_start_w = None
        self._resize_start_h = None

    def boundingRect(self):
        return QRectF(0, 0, self.width, self.height)

    def set_title(self, new_title: str):
        self.title = new_title.strip() or "Grupp"
        self.update()

    def set_color(self, color):
        self.border_color = QColor(color)
        self.update()

    def set_size(self, w: float, h: float):
        self.prepareGeometryChange()
        self.width = max(self.MIN_W, float(w))
        self.height = max(self.MIN_H, float(h))
        self.update()

    def _hit_resize_handle(self, local_pos: QPointF) -> str | None:
        hs = self.HANDLE_SIZE
        in_right = (self.width - hs) <= local_pos.x() <= (self.width + 4)
        in_bottom = (self.height - hs) <= local_pos.y() <= (self.height + 4)
        if in_right and in_bottom:
            return "br"
        if in_right and 0 <= local_pos.y() <= self.height:
            return "r"
        if in_bottom and 0 <= local_pos.x() <= self.width:
            return "b"
        return None

    def contained_cards(self) -> list:
        scene = self.scene()
        if not scene:
            return []
        frame_rect = self.sceneBoundingRect()
        result = []
        for item in scene.items(frame_rect, Qt.ItemSelectionMode.IntersectsItemShape):
            if isinstance(item, (NoteCard, ImageCard, TimelineItem)) and frame_rect.contains(full_scene_rect(item).center()):
                result.append(item)
        return result

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = self.boundingRect()

        fill = QColor(self.border_color)
        fill.setAlpha(34)
        painter.setBrush(QBrush(fill))

        pen = QPen(QColor(ACCENT_COLOR) if self.isSelected() else self.border_color, 2.0 if self.isSelected() else 1.5)
        if not self.isSelected():
            pen.setStyle(Qt.PenStyle.DashLine)
        painter.setPen(pen)
        painter.drawRoundedRect(rect.adjusted(1.5, 1.5, -1.5, -1.5), 10, 10)   # inuti boundingRect, annars blir det spår

        header_h = 28.0
        header_rect = QRectF(0, 0, self.width, header_h)
        h_fill = QColor(self.border_color)
        h_fill.setAlpha(55)
        painter.setBrush(QBrush(h_fill))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(header_rect, 10, 10)
        painter.drawRect(QRectF(0, header_h - 8, self.width, 8))

        painter.setFont(QFont("Segoe UI", 10, QFont.Weight.Bold))
        painter.setPen(QColor("#eef1f5"))
        painter.drawText(
            QRectF(12, 0, self.width - 24, header_h),
            Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft,
            self.title
        )

        if self.isSelected() or self._resize_mode is not None:
            hs = 10.0
            corner = QRectF(self.width - hs - 3, self.height - hs - 3, hs, hs)
            painter.setBrush(QBrush(QColor(ACCENT_COLOR)))
            painter.setPen(QPen(QColor("#14171c"), 1.0))
            painter.drawRoundedRect(corner, 2.5, 2.5)

    def hoverMoveEvent(self, event):
        mode = self._hit_resize_handle(event.pos())
        if mode == "br":
            self.setCursor(Qt.CursorShape.SizeFDiagCursor)
        elif mode == "r":
            self.setCursor(Qt.CursorShape.SizeHorCursor)
        elif mode == "b":
            self.setCursor(Qt.CursorShape.SizeVerCursor)
        else:
            self.setCursor(Qt.CursorShape.ArrowCursor)
        super().hoverMoveEvent(event)

    def hoverLeaveEvent(self, event):
        if self._resize_mode is None:
            self.setCursor(Qt.CursorShape.ArrowCursor)
        super().hoverLeaveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            mode = self._hit_resize_handle(event.pos())
            if mode is not None:
                self._resize_mode = mode
                self._resize_start_scene = event.scenePos()
                self._resize_start_pos = QPointF(self.pos())
                self._resize_start_w = self.width
                self._resize_start_h = self.height
                self.setSelected(True)
                event.accept()
                return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._resize_mode is not None and self._resize_start_scene is not None:
            delta = event.scenePos() - self._resize_start_scene
            new_w = self._resize_start_w
            new_h = self._resize_start_h
            if self._resize_mode in ("r", "br"):
                new_w = max(self.MIN_W, self._resize_start_w + delta.x())
            if self._resize_mode in ("b", "br"):
                new_h = max(self.MIN_H, self._resize_start_h + delta.y())

            if self.scene() and self.scene().views():
                v = self.scene().views()[0]
                if isinstance(v, CorkboardView) and v.snap_to_grid:
                    if self._resize_mode in ("r", "br"):
                        new_w = max(self.MIN_W, _snap_val(new_w))
                    if self._resize_mode in ("b", "br"):
                        new_h = max(self.MIN_H, _snap_val(new_h))

            self.set_size(new_w, new_h)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if self._resize_mode is not None and event.button() == Qt.MouseButton.LeftButton:
            old_pos = self._resize_start_pos
            old_w = self._resize_start_w
            old_h = self._resize_start_h
            new_pos = QPointF(self.pos())
            new_w = self.width
            new_h = self.height

            self._resize_mode = None
            self._resize_start_scene = None
            self._resize_start_pos = None
            self._resize_start_w = None
            self._resize_start_h = None

            if old_w != new_w or old_h != new_h or old_pos != new_pos:
                if self.scene() and self.scene().views():
                    for v in self.scene().views():
                        if isinstance(v, CorkboardView):
                            v.undo_stack.push(
                                ResizeFrameCommand(self, old_pos, old_w, old_h, new_pos, new_w, new_h)
                            )
                            break
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            views = self.scene().views() if self.scene() else []
            parent_win = views[0] if views else None
            new_title, ok = QInputDialog.getText(parent_win, "Byt gruppnamn", "Rubrik:", text=self.title)
            if ok and new_title.strip():
                self.set_title(new_title)
                for v in views:
                    if isinstance(v, CorkboardView):
                        v.notify_board_changed()
            event.accept()
            return
        super().mouseDoubleClickEvent(event)

    def itemChange(self, change, value):
        if change == QGraphicsItem.GraphicsItemChange.ItemPositionHasChanged and self.scene():
            for line in self.lines:
                line.update_position()
        return super().itemChange(change, value)


IMAGE_REDUCE_STEPS = (3840, 2560, 1920, 1280)

GROUP_COLORS = [
    ("Blå", "#5b8def"), ("Grön", "#52b788"), ("Gul", "#e8c547"), ("Röd", "#e05a47"),
    ("Lila", "#9d79bc"), ("Turkos", "#52c2b8"), ("Grå", "#8a92a2"),
]


TIMELINE_H = 170.0                       # tickarnas höjd
TIMELINE_DEFAULT_FRACS = [(i + 0.5) / 5 for i in range(5)]


class TimelineStateCommand(QUndoCommand):
    """Bredd, färg och tickarnas lägen på en tidslinje (flytta tick, ändra bredd, jämna ut, färg)."""

    def __init__(self, view, timeline, before: dict, after: dict, label="Ändra tidslinje"):
        super().__init__(label)
        self.view, self.timeline, self.before, self.after = view, timeline, before, after

    def redo(self):
        self.timeline.apply_state(self.after)
        self.view.notify_board_changed()

    def undo(self):
        self.timeline.apply_state(self.before)
        self.view.notify_board_changed()


class TickMembershipCommand(QUndoCommand):
    """Lägger till (add=True) eller tar bort en tick. Trådar på tickan hanteras av RemoveItemsCommand i samma makro."""

    def __init__(self, view, timeline, tick, add: bool):
        super().__init__("Lägg till tick" if add else "Ta bort tick")
        self.view, self.timeline, self.tick, self.add = view, timeline, tick, add

    def _do(self, add: bool):
        if add:
            self.timeline.attach_tick(self.tick)
        else:
            self.timeline.detach_tick(self.tick)
        self.view.notify_board_changed()

    def redo(self):
        self._do(self.add)

    def undo(self):
        self._do(not self.add)


class TickLabelCommand(QUndoCommand):
    def __init__(self, view, tick, old: str, new: str):
        super().__init__("Text på tick")
        self.view, self.tick, self.old, self.new = view, tick, old, new

    def redo(self):
        self.tick.set_label(self.new)
        self.view.notify_board_changed()

    def undo(self):
        self.tick.set_label(self.old)
        self.view.notify_board_changed()


class TimelineTick(QGraphicsObject):
    """En tick på en tidslinje. Trådar fästs här; den kan dras i sidled längs linjen."""
    HALF_W = 9.0
    LABEL_H = 38.0
    LABEL_GAP = 8.0

    def __init__(self, timeline, frac: float, node_id: str | None = None, label: str = ""):
        super().__init__()
        self.timeline = timeline
        self.node_id = node_id or str(uuid.uuid4())
        self.label = label or ""
        self.frac = float(frac)
        self.lines = []
        self._ready = False
        self._before = None
        self._hover = False
        self.setParentItem(timeline)
        self.setPos(timeline.along(self.frac * timeline.width))
        self.setAcceptHoverEvents(True)
        self.setCursor(Qt.CursorShape.SizeVerCursor if timeline.vertical else Qt.CursorShape.SizeHorCursor)
        self.setFlags(QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
                      QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges)
        self._ready = True

    @staticmethod
    def _label_font() -> QFont:
        f = QFont()
        f.setPointSizeF(16.0)
        f.setBold(True)
        return f

    def axis_pos(self) -> float:
        """Läge längs tidslinjen (x för vågrät, y för lodrät)."""
        return self.y() if self.timeline.vertical else self.x()

    def label_rect(self) -> QRectF:
        w = 104.0
        if self.label:
            w = max(w, QFontMetricsF(self._label_font()).horizontalAdvance(self.label) + 28.0)
        if self.timeline.vertical:               # textrutan till vänster om en vågrät tick
            return QRectF(-TIMELINE_H / 2 - self.LABEL_GAP - w, -self.LABEL_H / 2, w, self.LABEL_H)
        return QRectF(-w / 2, -TIMELINE_H / 2 - self.LABEL_GAP - self.LABEL_H, w, self.LABEL_H)

    def bar_rect(self) -> QRectF:
        if self.timeline.vertical:
            return QRectF(-TIMELINE_H / 2, -self.HALF_W, TIMELINE_H, 2 * self.HALF_W)
        return QRectF(-self.HALF_W, -TIMELINE_H / 2, 2 * self.HALF_W, TIMELINE_H)

    def set_label(self, text: str):
        self.prepareGeometryChange()
        self.label = text or ""
        self.update()

    def boundingRect(self):
        return self.bar_rect().adjusted(-2, -2, 2, 2).united(self.label_rect().adjusted(-2, -2, 2, 2))

    def shape(self):
        path = QPainterPath()
        path.addRect(self.bar_rect())
        path.addRect(self.label_rect())
        return path

    def mouseDoubleClickEvent(self, event):
        view = self._view()
        if event.button() == Qt.MouseButton.LeftButton and view is not None:
            view.edit_tick_label(self)
            event.accept()
            return
        super().mouseDoubleClickEvent(event)

    def connection_rect(self) -> QRectF:
        c = self.mapToScene(QPointF(0, 0))
        return QRectF(c.x() - 7, c.y() - 7, 14, 14)

    def hoverEnterEvent(self, event):
        self._hover = True
        self.update()

    def hoverLeaveEvent(self, event):
        self._hover = False
        self.update()

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        col = QColor("#8fb4ff") if self._hover else QColor(self.timeline.color if not self.timeline.isSelected() else "#5b8def")
        pen = QPen(col, 4.0 if self._hover else 3.4)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        painter.setPen(pen)
        if self.timeline.vertical:
            painter.drawLine(QPointF(-TIMELINE_H / 2, 0), QPointF(TIMELINE_H / 2, 0))
        else:
            painter.drawLine(QPointF(0, -TIMELINE_H / 2), QPointF(0, TIMELINE_H / 2))
        bg, fg = self.timeline.label_colors()
        r = self.label_rect()
        if self.label:
            if bg:
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(QColor(bg)))
                painter.drawRoundedRect(r, 8, 8)
            painter.setPen(QColor(fg))
            painter.setFont(self._label_font())
            painter.drawText(r, Qt.AlignmentFlag.AlignCenter, self.label)
        elif self._hover or self.timeline.isSelected():
            dash = QPen(QColor("#6b7384"), 1.2, Qt.PenStyle.DashLine)
            painter.setPen(dash)
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.drawRoundedRect(r, 6, 6)
            painter.setFont(self._label_font())
            painter.drawText(r, Qt.AlignmentFlag.AlignCenter, "Dubbelklicka")

    def itemChange(self, change, value):
        if self._ready:
            if change == QGraphicsItem.GraphicsItemChange.ItemPositionChange:
                w = self.timeline.width
                d = value.y() if self.timeline.vertical else value.x()
                return self.timeline.along(min(max(d, 0.0), w))
            if change == QGraphicsItem.GraphicsItemChange.ItemPositionHasChanged:
                w = self.timeline.width
                if w > 0:
                    self.frac = self.axis_pos() / w
                for ln in self.lines:
                    ln.update_position()
        return super().itemChange(change, value)

    def _view(self):
        sc = self.scene()
        return next((v for v in sc.views() if isinstance(v, CorkboardView)), None) if sc else None

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._before = self.timeline.snapshot()
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        super().mouseReleaseEvent(event)
        before, self._before = self._before, None
        view = self._view()
        if before is not None and view is not None:
            after = self.timeline.snapshot()
            if after != before:
                view.undo_stack.push(TimelineStateCommand(view, self.timeline, before, after, "Flytta tick"))


class TimelineItem(QGraphicsObject):
    """Tidslinje: en vågrät linje med ticks. Årtal läggs som vanliga textkort, och trådar dras från ticks till lappar."""
    MIN_W = 120.0
    HANDLE_R = 7.0

    def __init__(self, width: float = 640.0, color: str = "#e2e6ed", fracs=None, timeline_id: str | None = None,
                 bg: str = "", fg: str = "", vertical: bool = False):
        super().__init__()
        self.vertical = bool(vertical)
        self.timeline_id = timeline_id or str(uuid.uuid4())
        self.width = max(self.MIN_W, float(width))
        self.color = QColor(color)
        self.bg = normalize_math_bg(bg)
        self.fg = normalize_math_fg(fg)
        self.ticks: list[TimelineTick] = []
        self._resize = None
        self.setZValue(2.5)
        self.setAcceptHoverEvents(True)
        self.setFlags(QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
                      QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
                      QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges)
        for f in (fracs if fracs else TIMELINE_DEFAULT_FRACS):
            self.ticks.append(TimelineTick(self, f))

    @property
    def lines(self) -> list:
        """Alla trådar som sitter på någon tick (så att ta bort/flytta/spara fungerar som för andra kort)."""
        out = []
        for t in self.ticks:
            for ln in t.lines:
                if ln not in out:
                    out.append(ln)
        return out

    def along(self, d: float) -> QPointF:
        """Punkt på linjen på avståndet d från början."""
        return QPointF(0.0, d) if self.vertical else QPointF(d, 0.0)

    def label_colors(self) -> tuple[str, str]:
        """(bakgrund eller '', textfärg) för tickarnas textrutor."""
        fg = self.fg or (math_text_color_for(self.bg) if self.bg else "#e2e6ed")
        return self.bg, fg

    def boundingRect(self):
        if self.vertical:
            return QRectF(-TIMELINE_H / 2 - 6, -12, TIMELINE_H + 12, self.width + 24)
        return QRectF(-12, -TIMELINE_H / 2 - 6, self.width + 24, TIMELINE_H + 12)

    def shape(self):
        path = QPainterPath()
        if self.vertical:
            path.addRect(QRectF(-9, 0, 18, self.width))
        else:
            path.addRect(QRectF(0, -9, self.width, 18))
        path.addEllipse(self.along(self.width), self.HANDLE_R + 4, self.HANDLE_R + 4)
        return path

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        col = QColor("#5b8def") if self.isSelected() else self.color
        pen = QPen(col, 4.4)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        painter.setPen(pen)
        painter.drawLine(QPointF(0, 0), self.along(self.width))
        if self.isSelected():
            painter.setBrush(QBrush(col))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawEllipse(self.along(self.width), self.HANDLE_R, self.HANDLE_R)

    # ----- tillstånd (ångra/gör om, sparning) -----
    def snapshot(self) -> dict:
        return {"w": self.width, "vert": self.vertical, "color": self.color.name(), "bg": self.bg, "fg": self.fg,
                "fracs": [(t, t.frac) for t in self.ticks]}

    def apply_state(self, st: dict):
        self.prepareGeometryChange()
        self.width = float(st["w"])
        self.vertical = bool(st.get("vert", self.vertical))
        self.color = QColor(st["color"])
        self.bg = st.get("bg", self.bg)
        self.fg = st.get("fg", self.fg)
        for t, f in st["fracs"]:
            t._ready = False
            t.frac = float(f)
            t.setPos(self.along(f * self.width))
            t._ready = True
        for t in self.ticks:
            t.prepareGeometryChange()
            t.setCursor(Qt.CursorShape.SizeVerCursor if self.vertical else Qt.CursorShape.SizeHorCursor)
            t.update()
            for ln in t.lines:
                ln.update_position()
        self.update()

    def set_width(self, w: float):
        st = self.snapshot()
        st["w"] = max(self.MIN_W, float(w))
        self.apply_state(st)

    def attach_tick(self, tick: TimelineTick):
        if tick not in self.ticks:
            self.ticks.append(tick)
        tick.setParentItem(self)
        tick._ready = False
        tick.setPos(self.along(tick.frac * self.width))
        tick._ready = True
        for ln in tick.lines:
            ln.update_position()

    def detach_tick(self, tick: TimelineTick):
        if tick in self.ticks:
            self.ticks.remove(tick)
        sc = tick.scene()
        tick.setParentItem(None)
        if sc is not None and tick.scene() is sc:
            sc.removeItem(tick)

    def even_state(self) -> dict:
        st = self.snapshot()
        order = sorted(self.ticks, key=lambda t: t.frac)
        n = len(order)
        st["fracs"] = [(t, (i + 0.5) / n) for i, t in enumerate(order)]
        return st

    def _view(self):
        sc = self.scene()
        return next((v for v in sc.views() if isinstance(v, CorkboardView)), None) if sc else None

    def _on_handle(self, local: QPointF) -> bool:
        e = self.along(self.width)
        return abs(local.x() - e.x()) <= self.HANDLE_R + 5 and abs(local.y() - e.y()) <= self.HANDLE_R + 5

    def itemChange(self, change, value):
        if change == QGraphicsItem.GraphicsItemChange.ItemPositionHasChanged:
            for ln in self.lines:
                ln.update_position()
        return super().itemChange(change, value)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.isSelected() and self._on_handle(event.pos()):
            self._resize = (self.snapshot(), event.scenePos().y() if self.vertical else event.scenePos().x(), self.width)
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._resize is not None:
            _st, x0, w0 = self._resize
            self.set_width(w0 + ((event.scenePos().y() if self.vertical else event.scenePos().x()) - x0))
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if self._resize is not None:
            before = self._resize[0]
            self._resize = None
            view = self._view()
            after = self.snapshot()
            if view is not None and (after["w"] != before["w"]):
                view.undo_stack.push(TimelineStateCommand(view, self, before, after, "Ändra tidslinjens bredd"))
            event.accept()
            return
        super().mouseReleaseEvent(event)


class DrawItem(QGraphicsPathItem):
    """Vektorritning på tavlan: frihand, linje, pil, rektangel eller ellips."""
    KINDS = ("pen", "line", "arrow", "rect", "ellipse")

    def __init__(self, kind: str, points: list, color="#e8e8e8", width=3.0, item_id=None):
        super().__init__()
        self.kind = kind if kind in self.KINDS else "pen"
        self.points = [QPointF(pt) for pt in points]
        self.color = QColor(color)
        self.line_width = float(width)
        self.item_id = item_id or str(uuid.uuid4())
        self.lines = []
        self.setZValue(1.5)
        self.setFlags(
            QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self.rebuild()

    @staticmethod
    def build_path(kind: str, pts: list, width: float) -> QPainterPath:
        path = QPainterPath()
        if not pts:
            return path
        p0, p1 = pts[0], pts[-1]
        if kind == "pen":
            path.moveTo(p0)
            if len(pts) == 1:
                path.lineTo(p0 + QPointF(0.01, 0.0))
            elif len(pts) == 2:
                path.lineTo(p1)
            else:
                for i in range(1, len(pts) - 1):
                    mid = (pts[i] + pts[i + 1]) / 2.0
                    path.quadTo(pts[i], mid)
                path.lineTo(p1)
        elif kind in ("line", "arrow"):
            path.moveTo(p0)
            path.lineTo(p1)
            if kind == "arrow":
                dx, dy = p1.x() - p0.x(), p1.y() - p0.y()
                if math.hypot(dx, dy) > 1.0:
                    ang = math.atan2(dy, dx)
                    head = 12.0 + width * 2.0
                    for da in (0.45, -0.45):
                        path.moveTo(p1)
                        path.lineTo(QPointF(p1.x() - head * math.cos(ang - da), p1.y() - head * math.sin(ang - da)))
        elif kind == "rect":
            path.addRect(QRectF(p0, p1).normalized())
        elif kind == "ellipse":
            path.addEllipse(QRectF(p0, p1).normalized())
        return path

    def rebuild(self):
        self.prepareGeometryChange()
        self.setPath(self.build_path(self.kind, self.points, self.line_width))
        pen = QPen(self.color, self.line_width, Qt.PenStyle.SolidLine,
                   Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        self.setPen(pen)
        self.setBrush(QBrush(Qt.BrushStyle.NoBrush))

    def set_color(self, color):
        self.color = QColor(color)
        self.rebuild()

    def set_line_width(self, width: float):
        self.line_width = float(width)
        self.rebuild()

    def shape(self):
        stroker = QPainterPathStroker()
        stroker.setWidth(max(self.line_width, 12.0))
        return stroker.createStroke(self.path())

    def to_dict(self) -> dict:
        return {
            "id": self.item_id, "kind": self.kind,
            "points": [[pt.x(), pt.y()] for pt in self.points],
            "color": self.color.name(), "width": self.line_width,
            "x": self.pos().x(), "y": self.pos().y(),
        }


class ImageCard(QGraphicsPixmapItem):
    """Bildkort. Stora bilder (över LARGE px) lagras komprimerade (PNG-bytes) och visas via en liten
    förhandsbild; fullupplösningen avkodas bara när man zoomar in (och hålls i en liten LRU-cache).
    Det gör att många 4K-bilder inte äter flera GB minne och att panorering/zoomning går smidigt."""
    LARGE = 1600
    PREVIEW = 1024
    FULL_CACHE_SIZE = 8
    _full_cache: "OrderedDict[ImageCard, bool]" = OrderedDict()

    def __init__(self, pixmap, node_id=None, tags=None, title="", scale=1.0, png: bytes | None = None):
        super().__init__(QPixmap())
        self._png: bytes | None = None
        self._full: QPixmap | None = None
        self._w = 0
        self._h = 0
        self.content_id = uuid.uuid4().hex
        self._set_content(pixmap, png)
        # Originalpixlarna behålls alltid; bara visningsstorleken (scale) krymper stora bilder.
        self.setTransformationMode(Qt.TransformationMode.SmoothTransformation)
        try:
            scale = float(scale)
        except (TypeError, ValueError):
            scale = 1.0
        if scale > 0 and abs(scale - 1.0) > 1e-6:
            self.setScale(scale)
        self.node_id = node_id or str(uuid.uuid4())
        self.lines = []
        self.tags = list(tags) if tags else []
        self.title = title or ""
        self.latex: str | None = None          # satt för formelkort (källa kan redigeras)
        self.latex_bg: str = ""                # vald bakgrundsfärg för formeln ('' = genomskinlig)
        self.latex_fg: str = ""                # vald textfärg ('' = automatisk, annars svart/vit)
        self.latex_pt: float = 18.0            # punktstorlek som bilden ritades i (ritas om vid storleksändring)
        self.text_src: str | None = None       # satt för fristående textkort (samma alternativ som formler)
        self._rs_start = None                  # pågående storleksändring: (scen-x vid start, skala vid start)
        self.gif_bytes: bytes | None = None    # originalfilen för animerad GIF (första rutan ligger i vanliga bilden)
        self.gif_id = uuid.uuid4().hex
        self.anim_paused = False
        self._movie = None
        self._movie_ba = None
        self._movie_buf = None
        self.setAcceptHoverEvents(True)
        self.setZValue(2)
        self.setFlags(
            QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self._update_tooltip()

    # ---------- innehåll ----------
    def _set_content(self, pixmap: QPixmap | None, png: bytes | None = None):
        self.prepareGeometryChange()
        self._drop_full()
        if png is not None:
            img = QImage.fromData(png)
            pixmap = QPixmap.fromImage(img) if not img.isNull() else QPixmap()
        pixmap = pixmap if pixmap is not None else QPixmap()
        self._w, self._h = pixmap.width(), pixmap.height()
        if max(self._w, self._h) > self.LARGE:
            self._png = png if png is not None else _pixmap_png_bytes(pixmap)
            preview = pixmap.scaled(self.PREVIEW, self.PREVIEW, Qt.AspectRatioMode.KeepAspectRatio,
                                    Qt.TransformationMode.SmoothTransformation)
            QGraphicsPixmapItem.setPixmap(self, preview)
        else:
            self._png = None
            QGraphicsPixmapItem.setPixmap(self, pixmap)
        # Färdigkodad PNG sparas för små bilder också, så Ctrl+S inte kodar om alla bilder varje gång.
        self._small_png = png if (png is not None and self._png is None) else None
        self.content_id = uuid.uuid4().hex
        self.update()

    # ---------- animerad GIF ----------
    def set_gif(self, data: bytes | None) -> bool:
        """Kopplar en animerad GIF till kortet. Returnerar False om filen inte är animerad (då visas bara bilden)."""
        self._stop_movie(drop=True)
        if not data or not is_animated_gif(data):
            self.gif_bytes = None
            return False
        self._movie_ba = QByteArray(data)
        self._movie_buf = QBuffer(self._movie_ba)
        self._movie_buf.open(QIODevice.OpenModeFlag.ReadOnly)
        mv = QMovie()
        mv.setDevice(self._movie_buf)
        mv.setCacheMode(QMovie.CacheMode.CacheNone)
        if not mv.isValid():
            self._stop_movie(drop=True)
            self.gif_bytes = None
            return False
        mv.frameChanged.connect(lambda _n: self.update())
        self._movie = mv
        self.gif_bytes = bytes(data)
        self.sync_animation()
        return True

    def _stop_movie(self, drop: bool = False):
        if self._movie is not None:
            self._movie.stop()
            if drop:
                self._movie.deleteLater()
                self._movie = None
                self._movie_buf = None
                self._movie_ba = None

    def sync_animation(self):
        """Spelar bara när kortet ligger i en synlig vy och inte är pausat (sparar processor på dolda flikar)."""
        mv = self._movie
        if mv is None:
            return
        sc = self.scene()
        visible = sc is not None and any(v.isVisible() for v in sc.views())
        want = visible and not self.anim_paused
        running = mv.state() == QMovie.MovieState.Running
        if want and not running:
            mv.start()
        elif not want and running:
            mv.stop()
        self.update()

    def set_anim_paused(self, paused: bool):
        self.anim_paused = bool(paused)
        self.sync_animation()

    def _drop_full(self):
        self._full = None
        ImageCard._full_cache.pop(self, None)

    def full_size(self) -> tuple[int, int]:
        return self._w, self._h

    def pixmap(self) -> QPixmap:                       # fullupplöst bild (avkodas vid behov)
        if self._png is None:
            return QGraphicsPixmapItem.pixmap(self)
        if self._full is None:
            self._full = QPixmap.fromImage(QImage.fromData(self._png))
            ImageCard._full_cache[self] = True
            while len(ImageCard._full_cache) > self.FULL_CACHE_SIZE:
                old, _ = ImageCard._full_cache.popitem(last=False)
                old._full = None
        else:
            ImageCard._full_cache.move_to_end(self)
        return self._full

    def png_bytes(self) -> bytes:
        if self._png is not None:
            return self._png
        sp = getattr(self, "_small_png", None)
        if sp is None:
            sp = self._small_png = _pixmap_png_bytes(QGraphicsPixmapItem.pixmap(self))   # kodas en gång per innehåll
        return sp

    def approx_memory_mb(self) -> float:
        return self._w * self._h * 4 / 1e6

    def release(self):
        self._drop_full()

    def _image_rect(self) -> QRectF:
        if self._png is not None:
            return QRectF(0, 0, self._w, self._h)
        return QGraphicsPixmapItem.boundingRect(self)

    def shape(self):
        if self._png is None and not (getattr(self, "latex", None) or getattr(self, "text_src", None) is not None):
            path = super().shape()
            if self.isSelected():                    # storlekshandtaget ska gå att ta tag i även över genomskinliga pixlar
                hp = QPainterPath()
                hp.addRect(self._handle_rect())
                path = path.united(hp)               # united, så att överlappet inte blir ett hål
            return path
        path = QPainterPath()
        path.addRect(self._image_rect())             # formler och fria texter: hela rutan är träffyta (inte bara tecknen)
        return path

    HANDLE_PX = 12.0
    MAX_RENDER_SIDE = 6000          # största sida (px) när en formel ritas om vid förstoring

    def _view_zoom(self) -> float:
        sc = self.scene()
        if sc is not None and sc.views():
            return abs(sc.views()[0].transform().m11()) or 1.0
        return 1.0

    def _handle_rect(self, lod: float | None = None) -> QRectF:
        lod = lod or max(1e-6, self.scale() * self._view_zoom())
        r = self._image_rect()
        hs = min(self.HANDLE_PX / lod, max(4.0, max(r.width(), r.height()) / 3.0))
        gap = 2.0 / lod
        return QRectF(r.right() - hs - gap, r.bottom() - hs - gap, hs, hs)

    def hoverMoveEvent(self, event):
        if self.isSelected() and self._handle_rect().contains(event.pos()):
            self.setCursor(Qt.CursorShape.SizeFDiagCursor)
        else:
            self.setCursor(Qt.CursorShape.ArrowCursor)
        super().hoverMoveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.isSelected() and self._handle_rect().contains(event.pos()):
            self._rs_start = (event.scenePos().x() - self.scenePos().x(), self.scale())
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._rs_start is not None:
            dx0, s0 = self._rs_start
            dx = event.scenePos().x() - self.scenePos().x()
            if dx0 > 1.0:
                self.set_display_scale(min(40.0, max(0.02, s0 * dx / dx0)))
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if self._rs_start is not None and event.button() == Qt.MouseButton.LeftButton:
            _dx0, old_scale = self._rs_start
            self._rs_start = None
            self._finish_resize(old_scale)
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def render_source(self, pt: float):
        """Ritar formelns/textens bild i given punktstorlek med kortets bakgrund och textfärg."""
        if self.latex:
            return render_latex(self.latex, "#e2e6ed", pt, self.latex_bg, self.latex_fg)
        if self.text_src is not None:
            return render_text_image(self.text_src, "#e2e6ed", pt, self.latex_bg, self.latex_fg)
        return None

    def _finish_resize(self, old_scale: float):
        new_scale = self.scale()
        if abs(new_scale - old_scale) < 1e-6:
            return
        view = next((v for v in (self.scene().views() if self.scene() else []) if isinstance(v, CorkboardView)), None)
        if view is None:
            return
        old_png = new_png = old_pt = new_pt = None
        final_scale = new_scale
        if self.latex or self.text_src is not None:
            # rita om formeln/texten i den nya storleken, så blir den skarp i stället för uppskalad
            k = new_scale / (96.0 / MATH_DPI)
            k = min(k, self.MAX_RENDER_SIDE / max(1, self._w, self._h))
            pt = max(2.0, self.latex_pt * k)
            k = pt / self.latex_pt
            img = self.render_source(pt)
            if img is not None:
                old_png, old_pt = self.png_bytes(), self.latex_pt
                new_png, new_pt = _qimage_png_bytes(img), pt
                final_scale = new_scale * max(1, self._w) / max(1, img.width())     # exakt den bredd användaren drog till
        view.undo_stack.push(ResizeImageCommand(view, self, old_scale, final_scale, old_png, new_png, old_pt, new_pt))

    def set_display_scale(self, scale: float):
        self.prepareGeometryChange()
        self.setScale(max(0.02, float(scale)))
        for line in self.lines:
            line.update_position()
        self.update()

    def _update_tooltip(self):
        parts = []
        if self.title:
            parts.append(f"Bild: {self.title}")
        if self.tags:
            parts.append("Taggar: " + ", ".join(f"#{t}" for t in self.tags))
        self.setToolTip("\n".join(parts))

    def set_tags(self, tags):
        self.prepareGeometryChange()
        self.tags = list(tags)
        self._update_tooltip()
        for line in self.lines:
            line.update_position()
        self.update()

    def boundingRect(self):
        rect = self._image_rect()
        if self.tags:
            return QRectF(rect.x(), rect.y(), rect.width(), rect.height() + 26)
        return rect

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        frame = None
        if self._movie is not None and self._movie.state() == QMovie.MovieState.Running:
            frame = self._movie.currentPixmap()
        if frame is not None and not frame.isNull():
            painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            painter.drawPixmap(self._image_rect(), frame, QRectF(frame.rect()))
        elif self._png is None:
            super().paint(painter, option, widget)
        else:
            lod = option.levelOfDetailFromTransform(painter.worldTransform())
            use_full = lod * max(self._w, self._h) > self.PREVIEW * 1.05
            pm = self.pixmap() if use_full else QGraphicsPixmapItem.pixmap(self)
            painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            painter.drawPixmap(self._image_rect(), pm, QRectF(pm.rect()))

        img_rect = self._image_rect()
        painter.save()
        painter.setPen(QPen(QColor(ACCENT_COLOR), 2.2) if self.isSelected() else QPen(QColor("#363c49"), 1.2))
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawRoundedRect(img_rect.adjusted(1.5, 1.5, -1.5, -1.5), 4, 4)
        if self.isSelected():                                      # handtag för storleksändring (nedre högra hörnet)
            painter.setBrush(QBrush(QColor(ACCENT_COLOR)))
            painter.setPen(QPen(QColor("#14171c"), 1.0))
            painter.drawRoundedRect(self._handle_rect(option.levelOfDetailFromTransform(painter.worldTransform())), 2.5, 2.5)
        painter.restore()

        if self.tags:
            painter.save()
            painter.setFont(QFont("Segoe UI", 8, QFont.Weight.Bold))
            x_cursor = img_rect.x() + 4.0
            y_pos = img_rect.bottom() + 5.0
            fm = painter.fontMetrics()
            for t in self.tags:
                label = f"#{t}"
                w = fm.horizontalAdvance(label) + 10
                if x_cursor + w > img_rect.right() - 4:
                    break
                pill_rect = QRectF(x_cursor, y_pos, w, 17)
                painter.setBrush(QBrush(QColor("#1a1d24")))
                painter.setPen(QPen(get_tag_color(t), 1.0))
                painter.drawRoundedRect(pill_rect, 4, 4)
                painter.setPen(get_tag_color(t))
                painter.drawText(pill_rect, Qt.AlignmentFlag.AlignCenter, label)
                x_cursor += w + 4
            painter.restore()

    def itemChange(self, change, value):
        if change == QGraphicsItem.GraphicsItemChange.ItemPositionHasChanged:
            for line in self.lines:
                line.update_position()
        elif change == QGraphicsItem.GraphicsItemChange.ItemSceneHasChanged and self._movie is not None:
            QTimer.singleShot(0, self.sync_animation)               # efter att kortet hamnat i (eller lämnat) scenen
        return super().itemChange(change, value)


LINK_SCHEME = "cwlink:"            # länkar i lappar: anchorHref = cwlink:<målets node_id>

DEFAULT_NOTE_TEXT = ""                                         # nya lappar börjar med en tom ruta


class PlainNoteText(QGraphicsTextItem):
    """Textfält i en anteckningslapp: allt som klistras in eller släpps in blir ren text."""

    def keyPressEvent(self, event):
        if event.matches(QKeySequence.StandardKey.Paste) or (
                event.key() == Qt.Key.Key_Insert and event.modifiers() & Qt.KeyboardModifier.ShiftModifier):
            self._paste_plain()
            event.accept()
            return
        super().keyPressEvent(event)

    def _paste_plain(self):
        text = QApplication.clipboard().text()
        if text:
            self.textCursor().insertText(simplify_math_in_text(text))

    def mousePressEvent(self, event):
        # Medan lappen redigeras följs länkar med Ctrl+klick (vanligt klick placerar markören)
        note = self.parentItem()
        if (event.button() == Qt.MouseButton.LeftButton and event.modifiers() & Qt.KeyboardModifier.ControlModifier
                and isinstance(note, NoteCard)):
            href = self.document().documentLayout().anchorAt(event.pos())
            mgr = note.link_mgr()
            if href.startswith(LINK_SCHEME) and mgr is not None and mgr.pick is None:
                mgr.go_to(href[len(LINK_SCHEME):])
                event.accept()
                return
        super().mousePressEvent(event)

    def end_editing(self):
        """Avslutar redigering: markeringen tas bort och fältet slutar ta emot text."""
        cur = self.textCursor()
        cur.clearSelection()
        self.setTextCursor(cur)
        self.setTextInteractionFlags(Qt.TextInteractionFlag.NoTextInteraction)

    def focusOutEvent(self, event):
        super().focusOutEvent(event)
        # Popup (högerklicksmenyn) tar fokus tillfälligt – då pågår redigeringen fortfarande.
        if event.reason() != Qt.FocusReason.PopupFocusReason:
            self.end_editing()

    def contextMenuEvent(self, event):
        if not (self.textInteractionFlags() & Qt.TextInteractionFlag.TextEditable):
            event.ignore()
            return
        menu = QMenu()
        act_cut = menu.addAction("Klipp ut")
        act_copy = menu.addAction("Kopiera")
        act_paste = menu.addAction("Klistra in som ren text")
        menu.addSeparator()
        act_all = menu.addAction("Markera allt")
        note = self.parentItem()
        act_link = act_unlink = None
        href_here = self.document().documentLayout().anchorAt(event.pos())
        hit_pos = self.document().documentLayout().hitTest(event.pos(), Qt.HitTestAccuracy.ExactHit)
        if isinstance(note, NoteCard) and note.link_mgr() is not None:
            menu.addSeparator()
            act_link = menu.addAction("Länka markerad text till lapp…")
            act_link.setEnabled(self.textCursor().hasSelection())
            if href_here.startswith(LINK_SCHEME):
                act_unlink = menu.addAction("Ta bort länken")
        cur = self.textCursor()
        act_cut.setEnabled(cur.hasSelection())
        act_copy.setEnabled(cur.hasSelection())
        act_paste.setEnabled(bool(QApplication.clipboard().text()))
        chosen = menu.exec(event.screenPos())
        if chosen == act_cut:
            QApplication.clipboard().setText(cur.selectedText().replace("\u2029", "\n"))
            cur.removeSelectedText()
        elif chosen == act_copy:
            QApplication.clipboard().setText(cur.selectedText().replace("\u2029", "\n"))
        elif chosen == act_paste:
            self._paste_plain()
        elif chosen == act_all:
            c = self.textCursor()
            c.select(QTextCursor.SelectionType.Document)
            self.setTextCursor(c)
        elif act_link is not None and chosen == act_link:
            note.begin_link_from_selection()
        elif act_unlink is not None and chosen == act_unlink:
            mgr = note.link_mgr()
            if mgr is not None:
                start = next((s for s, e, t in note.get_links() if s <= hit_pos < e), None)
                mgr.remove_link(note, href_here[len(LINK_SCHEME):], start)
        event.accept()

    def dragEnterEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()

    def dragMoveEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()

    def dropEvent(self, event):
        if event.mimeData().hasText():
            self.textCursor().insertText(simplify_math_in_text(event.mimeData().text()))
            event.acceptProposedAction()
        else:
            super().dropEvent(event)


class NoteCard(QGraphicsObject):
    def __init__(self, text="Dubbelklicka för att skriva...", bg_color="#e8c547", node_id=None, tags=None,
                 source=None):
        super().__init__()
        self.source = dict(source) if isinstance(source, dict) else None
        self.node_id = node_id or str(uuid.uuid4())
        self.bg_color = QColor(bg_color)
        self.lines = []
        self.tags = list(tags) if tags else []
        self.width = 224
        self.min_height = 140
        self._rs = None                       # pågående storleksändring: (scen-pos, bredd, höjd, synlig höjd)
        self.link_from: list[str] = []        # node_id på lapparna som länkar hit (en lapp kan ha flera inkommande länkar)
        self._has_link = False
        self._link_count = 0
        self._fixing = False
        self._press_scene = None
        self._follow_token = 0
        self.setZValue(2)
        self.setAcceptHoverEvents(True)
        self.setFlags(
            QGraphicsItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )

        self.text_item = PlainNoteText(self)
        self.text_item.setPlainText(text)
        self.text_item.setTextWidth(self.width - 28)
        self.text_item.setPos(14, 16)
        self.text_item.setFont(QFont("Segoe UI", 10))
        self._update_text_contrast()
        self._update_tooltip()

        self.text_item.document().contentsChanged.connect(self._on_text_changed)
        self.text_item.document().contentsChange.connect(self._on_contents_change)

    def _update_tooltip(self):
        parts = []
        if self.tags:
            parts.append("Taggar: " + ", ".join(f"#{t}" for t in self.tags))
        if self.source:
            parts.append("Källa: " + str(self.source.get("title", "")))
        self.setToolTip("\n".join(parts))

    def set_tags(self, tags):
        self.prepareGeometryChange()
        self.tags = list(tags)
        self._update_tooltip()
        for line in self.lines:
            line.update_position()
        self.update()

    def _update_text_contrast(self):
        text_color = QColor("#15171a") if self.bg_color.lightness() > 135 else QColor("#eef1f5")
        self.text_item.setDefaultTextColor(text_color)
        if self._has_link:
            self.set_links(self.get_links())

    def set_note_color(self, color):
        self.bg_color = QColor(color)
        self._update_text_contrast()
        self.update()

    def _on_text_changed(self):
        self.prepareGeometryChange()
        for line in self.lines:
            line.update_position()
        self.update()
        if self._has_link and not self._fixing:
            n = len(self.get_links())
            if n < self._link_count:
                mgr = self.link_mgr()
                if mgr is not None:
                    mgr.prune_soon()
            self._link_count = n

    # ---------- länkar till andra lappar ----------
    def link_mgr(self):
        sc = self.scene()
        for v in (sc.views() if sc else []):
            m = getattr(v, "link_mgr", None)
            if m is not None:
                return m
        return None

    def link_color(self) -> str:
        return "#0b4fd1" if self.bg_color.lightness() > 135 else "#9bbcff"

    def get_links(self) -> list[tuple[int, int, str]]:
        """Länkade textavsnitt som (start, slut, målets node_id). Utläses ur dokumentet så att redigering följer med."""
        out: list[tuple[int, int, str]] = []
        block = self.text_item.document().begin()
        while block.isValid():
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    href = frag.charFormat().anchorHref()
                    if href.startswith(LINK_SCHEME):
                        tgt = href[len(LINK_SCHEME):]
                        s = frag.position()
                        e = s + frag.length()
                        if out and out[-1][2] == tgt and out[-1][1] == s:
                            out[-1] = (out[-1][0], e, tgt)
                        else:
                            out.append((s, e, tgt))
                it += 1
            block = block.next()
        return out

    def set_links(self, links):
        """Ersätter alla länkar i lappen (texten är oförändrad)."""
        doc = self.text_item.document()
        n_chars = max(0, doc.characterCount() - 1)
        self._fixing = True
        undo = doc.isUndoRedoEnabled()
        doc.setUndoRedoEnabled(False)
        try:
            cur = QTextCursor(doc)
            cur.select(QTextCursor.SelectionType.Document)
            cur.setCharFormat(QTextCharFormat())
            for s, e, t in links:
                s, e = max(0, int(s)), min(n_chars, int(e))
                if e <= s:
                    continue
                fmt = QTextCharFormat()
                fmt.setAnchor(True)
                fmt.setAnchorHref(LINK_SCHEME + str(t))
                fmt.setFontUnderline(True)
                fmt.setForeground(QBrush(QColor(self.link_color())))
                cur.setPosition(s)
                cur.setPosition(e, QTextCursor.MoveMode.KeepAnchor)
                cur.mergeCharFormat(fmt)
        finally:
            doc.setUndoRedoEnabled(undo)
            self._fixing = False
        self._has_link = bool(links)
        self._link_count = len(self.get_links())
        self.update()

    def link_at(self, card_pos: QPointF) -> str | None:
        href = self.text_item.document().documentLayout().anchorAt(card_pos - self.text_item.pos())
        return href[len(LINK_SCHEME):] if href.startswith(LINK_SCHEME) else None

    def begin_link_from_selection(self):
        mgr = self.link_mgr()
        cur = self.text_item.textCursor()
        if mgr is not None and cur.hasSelection():
            mgr.begin_pick(self, cur.selectionStart(), cur.selectionEnd())

    def _badge_rect(self) -> QRectF:
        return QRectF(self.width - 66, 2, 60, 14)

    def _on_contents_change(self, pos: int, removed: int, added: int):
        """Text som skrivs i kanten av en länk ska inte bli en del av länken."""
        if self._fixing or added <= 0 or not self._has_link:
            return
        doc = self.text_item.document()
        total = doc.characterCount() - 1

        def href_at(p_):
            if p_ < 0 or p_ >= total:
                return ""
            c = QTextCursor(doc)
            c.setPosition(p_)
            c.setPosition(p_ + 1, QTextCursor.MoveMode.KeepAnchor)
            return c.charFormat().anchorHref()
        first = href_at(pos)
        if not first.startswith(LINK_SCHEME):
            return
        if href_at(pos - 1) == first and href_at(pos + added) == first:
            return                                            # mitt inne i länken: texten blir en del av den
        self._fixing = True
        try:
            c = QTextCursor(doc)
            c.joinPreviousEditBlock()
            c.setPosition(pos)
            c.setPosition(min(pos + added, total), QTextCursor.MoveMode.KeepAnchor)
            fmt = QTextCharFormat()
            fmt.setAnchor(False)
            fmt.setAnchorHref("")
            fmt.setFontUnderline(False)
            fmt.setForeground(QBrush(self.text_item.defaultTextColor()))
            c.mergeCharFormat(fmt)
            c.endEditBlock()
        finally:
            self._fixing = False

    # ---------- storlek ----------
    MIN_W = 110.0
    MIN_H = 60.0

    def set_size(self, width: float, min_height: float):
        self.prepareGeometryChange()
        self.width = max(self.MIN_W, float(width))
        self.min_height = max(self.MIN_H, float(min_height))
        self.text_item.setTextWidth(self.width - 28)
        for line in self.lines:
            line.update_position()
        self.update()

    def _handle_rect(self) -> QRectF:
        r = self.boundingRect()
        return QRectF(r.right() - 14, r.bottom() - 14, 12, 12)

    def hoverMoveEvent(self, event):
        if self.isSelected() and self._handle_rect().contains(event.pos()):
            self.setCursor(Qt.CursorShape.SizeFDiagCursor)
        elif (self.link_from and self._badge_rect().contains(event.pos())) or self.link_at(event.pos()):
            self.setCursor(Qt.CursorShape.PointingHandCursor)
            mgr = self.link_mgr()
            if mgr is not None:
                if self.link_from and self._badge_rect().contains(event.pos()):
                    self.setToolTip(mgr.describe_incoming(self))
                else:
                    self.setToolTip(mgr.describe(self.link_at(event.pos())))
        else:
            self.unsetCursor()
            self._update_tooltip()
        super().hoverMoveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.isSelected() and self._handle_rect().contains(event.pos()):
            br = self.boundingRect()
            self._rs = (event.scenePos(), self.width, self.min_height, br.height())
            event.accept()
            return
        self._press_scene = event.scenePos() if event.button() == Qt.MouseButton.LeftButton else None
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._rs is not None:
            start, w0, _mh0, vis_h0 = self._rs
            d = event.scenePos() - start
            new_w, new_h = w0 + d.x(), vis_h0 + d.y()
            views = self.scene().views() if self.scene() else []
            if views and isinstance(views[0], CorkboardView) and views[0].snap_to_grid:
                new_w, new_h = _snap_val(new_w), _snap_val(new_h)
            self.set_size(new_w, new_h)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if self._rs is not None and event.button() == Qt.MouseButton.LeftButton:
            _start, w0, mh0, _vh = self._rs
            self._rs = None
            if abs(self.width - w0) > 0.01 or abs(self.min_height - mh0) > 0.01:
                view = next((v for v in (self.scene().views() if self.scene() else []) if isinstance(v, CorkboardView)), None)
                if view is not None:
                    view.undo_stack.push(ResizeNoteCommand(view, self, w0, mh0, self.width, self.min_height))
            event.accept()
            return
        pressed, self._press_scene = self._press_scene, None
        super().mouseReleaseEvent(event)
        if (pressed is not None and event.button() == Qt.MouseButton.LeftButton
                and (event.scenePos() - pressed).manhattanLength() < 4
                and not (self.text_item.textInteractionFlags() & Qt.TextInteractionFlag.TextEditable)):
            mgr = self.link_mgr()
            if mgr is None or mgr.pick is not None:
                return
            if self.link_from and self._badge_rect().contains(event.pos()):
                mgr.open_sources(self, event.screenPos())
                return
            target = self.link_at(event.pos())
            if target:
                # väntar ut dubbelklick (som startar redigering av texten) innan länken följs
                self._follow_token += 1
                token = self._follow_token
                QTimer.singleShot(QApplication.doubleClickInterval() + 30,
                                  lambda: token == self._follow_token and mgr.go_to(target))

    def boundingRect(self):
        extra_tag_space = 28 if self.tags else 0
        doc_height = self.text_item.boundingRect().height() + 28 + extra_tag_space
        h = max(self.min_height, doc_height)
        return QRectF(0, 0, self.width, h)

    def paint(self, painter, option, widget=None):
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = self.boundingRect()

        painter.setBrush(QBrush(self.bg_color))
        border_pen = QPen(QColor(ACCENT_COLOR), 2.2) if self.isSelected() else QPen(self.bg_color.darker(120), 1.0)
        painter.setPen(border_pen)
        painter.drawRoundedRect(rect.adjusted(1.5, 1.5, -1.5, -1.5), 7, 7)

        header_rect = QRectF(1, 1, self.width - 2, 7)
        painter.setBrush(QBrush(self.bg_color.darker(110)))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(header_rect, 5, 5)

        if self.tags:
            painter.setFont(QFont("Segoe UI", 8, QFont.Weight.Bold))
            x_cursor = 12.0
            y_pos = rect.height() - 24.0
            fm = painter.fontMetrics()
            for t in self.tags:
                label = f"#{t}"
                w = fm.horizontalAdvance(label) + 10
                if x_cursor + w > self.width - 10:
                    break
                pill_rect = QRectF(x_cursor, y_pos, w, 17)
                painter.setBrush(QBrush(QColor("#181b20")))
                painter.setPen(Qt.PenStyle.NoPen)
                painter.drawRoundedRect(pill_rect, 4, 4)
                painter.setPen(get_tag_color(t))
                painter.drawText(pill_rect, Qt.AlignmentFlag.AlignCenter, label)
                x_cursor += w + 5

        if self.link_from:                                         # bricka: den här lappen är länkmål, klick går tillbaka
            br_ = self._badge_rect()
            painter.setBrush(QBrush(QColor(ACCENT_COLOR)))
            painter.setPen(QPen(QColor("#14171c"), 1.0))
            painter.drawRoundedRect(br_, 4, 4)
            painter.setPen(QColor("#ffffff"))
            painter.setFont(QFont("Segoe UI", 8, QFont.Weight.Bold))
            painter.drawText(br_, Qt.AlignmentFlag.AlignCenter,
                             "↩ länk" if len(self.link_from) == 1 else f"↩ {len(self.link_from)} länkar")

        if self.isSelected():                                      # handtag för storleksändring
            painter.setBrush(QBrush(QColor(ACCENT_COLOR)))
            painter.setPen(QPen(QColor("#14171c"), 1.0))
            painter.drawRoundedRect(self._handle_rect(), 2.5, 2.5)

    def mouseDoubleClickEvent(self, event):
        self._follow_token += 1                               # dubbelklick = redigera, inte följ länk
        self.text_item.setTextInteractionFlags(Qt.TextInteractionFlag.TextEditorInteraction)
        self.text_item.setFocus(Qt.FocusReason.MouseFocusReason)
        super().mouseDoubleClickEvent(event)

    def focusOutEvent(self, event):
        self.text_item.setTextInteractionFlags(Qt.TextInteractionFlag.NoTextInteraction)
        super().focusOutEvent(event)

    def itemChange(self, change, value):
        if change == QGraphicsItem.GraphicsItemChange.ItemPositionHasChanged:
            for line in self.lines:
                line.update_position()
        return super().itemChange(change, value)


class CorkboardView(QGraphicsView):
    MIN_ZOOM = 0.05
    MAX_ZOOM = 6.0
    zoomChanged = pyqtSignal(float)
    colorsChanged = pyqtSignal()
    _internal_clipboard: dict | None = None

    def __init__(self, scene, on_change_cb=None):
        super().__init__(scene)
        self._on_change_cb = on_change_cb
        self.setAcceptDrops(True)
        self.setRenderHint(QPainter.RenderHint.Antialiasing)
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.AnchorUnderMouse)
        self.setResizeAnchor(QGraphicsView.ViewportAnchor.AnchorUnderMouse)
        self.setStyleSheet("background-color: #14171c; border: 1px solid #2b303a; border-radius: 4px;")

        self.undo_stack = QUndoStack(self)
        self.undo_stack.setUndoLimit(300)
        self._zoom = 1.0
        self.snap_to_grid = False
        self.source_cb = None
        self.link_mgr = None
        self._swallow_release = False

        self.active_color = QColor("#e05a47")
        self.active_pen_style = Qt.PenStyle.SolidLine
        self.active_arrow_mode = "none"
        self.active_note_color = QColor("#e8c547")
        self.active_group_color = QColor("#5b8def")

        self.tool = "select"
        self.draw_color = QColor("#f2f2f2")
        self.draw_width = 3.0
        self._draw_state: dict | None = None
        self._erase_state: list | None = None

        self.right_drag_mode = None
        self.start_card = None
        self.temp_line = None
        self.last_cut_pos = None
        self._right_press_pos = None

        self._is_panning = False
        self._pan_source = None
        self._space_held = False
        self._last_pan_pos = None

        self._drag_start_positions = {}
        self._frame_followers = {}
        self._active_editing_note: NoteCard | None = None

    def register_item(self, item):
        parent = self.parent()
        if isinstance(parent, BoardTab):
            parent.register_item(item)

    def unregister_item(self, item):
        parent = self.parent()
        if isinstance(parent, BoardTab):
            parent.unregister_item(item)

    def drawBackground(self, painter: QPainter, rect: QRectF):
        painter.save()
        painter.fillRect(rect, QColor("#14171c"))

        if self._zoom >= 0.25:
            grid_size = GRID_SIZE
            left = math.floor(rect.left() / grid_size) * grid_size
            top = math.floor(rect.top() / grid_size) * grid_size
            right = rect.right()
            bottom = rect.bottom()

            pen = QPen(QColor("#2c3340" if self.snap_to_grid else "#232832"))
            pen.setWidthF(1.8 if self._zoom >= 0.5 else 1.0)
            painter.setPen(pen)

            points = []
            x = left
            while x <= right:
                y = top
                while y <= bottom:
                    points.append(QPointF(x, y))
                    y += grid_size
                x += grid_size

            if points:
                painter.drawPoints(points)
        painter.restore()

    def set_snap_to_grid(self, enabled: bool):
        self.snap_to_grid = bool(enabled)
        self.viewport().update()

    def notify_board_changed(self):
        if callable(self._on_change_cb):
            self._on_change_cb()

    def reset_zoom(self):
        self.resetTransform()
        self._zoom = 1.0
        self.zoomChanged.emit(self._zoom)

    def fit_all_items(self):
        items_rect = self.scene().itemsBoundingRect()
        if items_rect.isNull() or items_rect.width() <= 0 or items_rect.height() <= 0:
            self.reset_zoom()
            return
        padded = items_rect.adjusted(-80, -80, 80, 80)
        self.fitInView(padded, Qt.AspectRatioMode.KeepAspectRatio)
        self._zoom = max(self.MIN_ZOOM, min(self.MAX_ZOOM, self.transform().m11()))
        self.zoomChanged.emit(self._zoom)

    def ensure_scene_bounds(self):
        items_rect = self.scene().itemsBoundingRect()
        view_rect_in_scene = self.mapToScene(self.viewport().rect().adjusted(-4000, -4000, 4000, 4000)).boundingRect()
        base_rect = QRectF(-8000, -8000, 18000, 18000)
        union_rect = base_rect.united(items_rect.adjusted(-1500, -1500, 1500, 1500)).united(view_rect_in_scene)
        if union_rect != self.scene().sceneRect():
            self.scene().setSceneRect(union_rect)

    def wheelEvent(self, event):
        modifiers = event.modifiers()
        delta_y = event.angleDelta().y()
        delta_x = event.angleDelta().x()
        delta = delta_y if delta_y != 0 else delta_x

        if delta == 0:
            super().wheelEvent(event)
            return

        if modifiers & Qt.KeyboardModifier.ControlModifier:
            vbar = self.verticalScrollBar()
            step = int(-delta / 120 * max(40, vbar.singleStep() * 3))
            vbar.setValue(vbar.value() + step)
            event.accept()
            return

        if modifiers & Qt.KeyboardModifier.ShiftModifier:
            hbar = self.horizontalScrollBar()
            step = int(-delta / 120 * max(40, hbar.singleStep() * 3))
            hbar.setValue(hbar.value() + step)
            event.accept()
            return

        factor = 1.16 if delta > 0 else 1.0 / 1.16
        new_zoom = self._zoom * factor
        if new_zoom < self.MIN_ZOOM:
            factor = self.MIN_ZOOM / self._zoom
            new_zoom = self.MIN_ZOOM
        elif new_zoom > self.MAX_ZOOM:
            factor = self.MAX_ZOOM / self._zoom
            new_zoom = self.MAX_ZOOM

        self._zoom = new_zoom
        self.scale(factor, factor)
        self.zoomChanged.emit(self._zoom)
        self.ensure_scene_bounds()
        event.accept()

    def _restyle_selected_lines(self, color=None, pen_style=None, arrow_mode=None):
        """Valet i verktygsfältet gäller även trådar som är markerade."""
        lines = [it for it in self.scene().selectedItems() if isinstance(it, ConnectionLine)]
        if not lines:
            return
        cmd = RestyleLinesCommand(self, lines, color, pen_style, arrow_mode)
        if not cmd.is_empty():
            self.undo_stack.push(cmd)

    def set_thread_color(self, color):
        self.active_color = QColor(color)
        self.colorsChanged.emit()
        self._restyle_selected_lines(color=color)

    def set_thread_style(self, pen_style):
        self.active_pen_style = pen_style
        self._restyle_selected_lines(pen_style=pen_style)

    def set_arrow_mode(self, arrow_mode):
        self.active_arrow_mode = arrow_mode
        self._restyle_selected_lines(arrow_mode=arrow_mode)

    def set_group_color(self, color):
        self.active_group_color = QColor(color)
        self.colorsChanged.emit()
        changed = False
        for item in self.scene().selectedItems():
            if isinstance(item, GroupFrame):
                item.set_color(color)
                changed = True
        if changed:
            self.notify_board_changed()

    # ---------- Ritverktyg ----------
    def set_tool(self, tool: str):
        self.tool = tool if tool in ("select", "pen", "line", "arrow", "rect", "ellipse", "erase") else "select"
        self._draw_state = None
        if self.tool == "select":
            self.viewport().setCursor(Qt.CursorShape.ArrowCursor)
        elif self.tool == "erase":
            self.viewport().setCursor(Qt.CursorShape.PointingHandCursor)
        else:
            self.viewport().setCursor(Qt.CursorShape.CrossCursor)
            self.scene().clearSelection()

    def set_draw_color(self, color):
        self.draw_color = QColor(color)
        self.colorsChanged.emit()
        changed = False
        for item in self.scene().selectedItems():
            if isinstance(item, DrawItem):
                item.set_color(color)
                changed = True
        if changed:
            self.notify_board_changed()

    def set_draw_width(self, width: float):
        self.draw_width = float(width)
        changed = False
        for item in self.scene().selectedItems():
            if isinstance(item, DrawItem):
                item.set_line_width(width)
                changed = True
        if changed:
            self.notify_board_changed()

    def _constrain(self, start: QPointF, pos: QPointF, shift: bool) -> QPointF:
        if self.snap_to_grid:
            pos = _snap_point(pos)
        if not shift:
            return pos
        dx, dy = pos.x() - start.x(), pos.y() - start.y()
        if self.tool in ("rect", "ellipse"):
            s = max(abs(dx), abs(dy))
            return QPointF(start.x() + math.copysign(s, dx or 1), start.y() + math.copysign(s, dy or 1))
        ang = round(math.atan2(dy, dx) / (math.pi / 4)) * (math.pi / 4)
        dist = math.hypot(dx, dy)
        return QPointF(start.x() + dist * math.cos(ang), start.y() + dist * math.sin(ang))

    def _begin_draw(self, scene_pos: QPointF):
        if self.tool == "erase":
            self._erase_state = []
            self._erase_at(scene_pos)
            return
        start = _snap_point(scene_pos) if (self.snap_to_grid and self.tool != "pen") else scene_pos
        item = DrawItem(self.tool, [start], self.draw_color, self.draw_width)
        self.scene().addItem(item)
        self._draw_state = {"item": item, "start": start}

    def _update_draw(self, scene_pos: QPointF, shift: bool):
        if self._erase_state is not None:
            self._erase_at(scene_pos)
            return
        st = self._draw_state
        if st is None:
            return
        item: DrawItem = st["item"]
        if item.kind == "pen":
            last = item.points[-1]
            if math.hypot(scene_pos.x() - last.x(), scene_pos.y() - last.y()) >= 1.5:
                item.points.append(QPointF(scene_pos))
                item.rebuild()
        else:
            item.points = [st["start"], self._constrain(st["start"], scene_pos, shift)]
            item.rebuild()

    def _erase_at(self, scene_pos: QPointF):
        r = 4.0 / max(self._zoom, 0.05) + 3.0
        area = QRectF(scene_pos.x() - r, scene_pos.y() - r, 2 * r, 2 * r)
        for it in self.scene().items(area):
            if isinstance(it, DrawItem) and it not in self._erase_state:
                self._erase_state.append(it)
                it.setVisible(False)

    def _finish_draw(self):
        if self._erase_state is not None:
            items, self._erase_state = self._erase_state, None
            for it in items:
                it.setVisible(True)
            if items:
                self.undo_stack.push(RemoveItemsCommand(self, items, []))
            return
        st, self._draw_state = self._draw_state, None
        if st is None:
            return
        item: DrawItem = st["item"]
        too_small = item.kind != "pen" and (
            len(item.points) < 2 or
            math.hypot(item.points[-1].x() - item.points[0].x(), item.points[-1].y() - item.points[0].y()) < 3.0)
        if too_small:
            self.scene().removeItem(item)
            return
        labels = {"pen": "Rita", "line": "Rita linje", "arrow": "Rita pil", "rect": "Rita rektangel", "ellipse": "Rita ellips"}
        self.undo_stack.push(AddNodeCommand(self, item, labels.get(item.kind, "Rita")))

    def set_note_color(self, color):
        self.active_note_color = QColor(color)
        self.colorsChanged.emit()
        changed = False
        for item in self.scene().selectedItems():
            if isinstance(item, NoteCard):
                item.set_note_color(color)
                changed = True
        if changed:
            self.notify_board_changed()

    # ----- formler -----
    def make_formula_card(self, latex: str, bg: str = "", fg: str = ""):
        img = render_latex(latex, "#e2e6ed", 18.0, bg, fg)
        if img is None:
            return None
        card = ImageCard(None, png=_qimage_png_bytes(img), scale=96.0 / MATH_DPI)
        card.latex = latex
        card.latex_bg = normalize_math_bg(bg)
        card.latex_fg = normalize_math_fg(fg)
        card.latex_pt = 18.0
        card.title = ""
        return card

    def add_formula_card(self, latex: str, pos: QPointF | None = None, bg: str = "", fg: str = ""):
        card = self.make_formula_card(latex, bg, fg)
        if card is None:
            return None
        if pos is None:
            pos = self.mapToScene(self.viewport().rect().center())
        if self.snap_to_grid:
            pos = _snap_point(pos)
        card.setPos(pos)
        self.undo_stack.push(AddNodeCommand(self, card, "Lägg till formel"))
        return card

    def new_formula_dialog(self, pos: QPointF | None = None, initial: str = ""):
        res = FormulaDialog.get_full(self, initial, None, None, True, "Ny formel")
        if res:
            if self.add_formula_card(res[0], pos, res[1], res[2]) is None:
                QMessageBox.warning(self, "Formel", "Formeln kunde inte ritas (matplotlib saknas eller LaTeX stöds inte).")

    def edit_formula_card(self, card):
        res = FormulaDialog.get_full(self, card.latex or "", card.latex_bg, card.latex_fg, True, "Redigera formel")
        if not res or (res[0] == card.latex and res[1] == card.latex_bg and res[2] == card.latex_fg):
            return
        latex, bg, fg = res
        img = render_latex(latex, "#e2e6ed", card.latex_pt, bg, fg)         # samma punktstorlek → samma visningsstorlek
        if img is None:
            QMessageBox.warning(self, "Formel", "Formeln kunde inte ritas.")
            return
        self.undo_stack.push(EditFormulaCommand(self, card, _qimage_png_bytes(img), latex, bg, fg))

    # ----- fristående text (samma alternativ som formler) -----
    def make_text_card(self, text: str, bg: str = "", fg: str = ""):
        img = render_text_image(text, "#e2e6ed", 18.0, bg, fg)
        if img is None:
            return None
        card = ImageCard(None, png=_qimage_png_bytes(img), scale=96.0 / MATH_DPI)
        card.text_src = text
        card.latex_bg = normalize_math_bg(bg)
        card.latex_fg = normalize_math_fg(fg)
        card.latex_pt = 18.0
        card.title = ""
        return card

    def add_text_card(self, text: str, pos: QPointF | None = None, bg: str = "", fg: str = ""):
        card = self.make_text_card(text, bg, fg)
        if card is None:
            return None
        if pos is None:
            pos = self.mapToScene(self.viewport().rect().center())
        if self.snap_to_grid:
            pos = _snap_point(pos)
        card.setPos(pos)
        self.undo_stack.push(AddNodeCommand(self, card, "Lägg till text"))
        return card

    def new_text_dialog(self, pos: QPointF | None = None):
        res = TextCardDialog.get_full(self, "", None, None, True, "Ny text")
        if res:
            self.add_text_card(res[0], pos, res[1], res[2])

    def edit_text_card(self, card):
        res = TextCardDialog.get_full(self, card.text_src or "", card.latex_bg, card.latex_fg, True, "Redigera text")
        if not res or (res[0] == card.text_src and res[1] == card.latex_bg and res[2] == card.latex_fg):
            return
        text, bg, fg = res
        img = render_text_image(text, "#e2e6ed", card.latex_pt, bg, fg)     # samma punktstorlek → samma visningsstorlek
        if img is None:
            return
        self.undo_stack.push(EditFormulaCommand(self, card, _qimage_png_bytes(img), text, bg, fg, attr="text_src"))

    def note_formulas_to_cards(self, note):
        """Ritar alla formler i en lapp som bildkort under lappen (texten lämnas orörd)."""
        text = note.text_item.toPlainText()
        sources = [v for k, v, _d in split_math_text(text) if k == "math"]
        y = note.sceneBoundingRect().bottom() + 14
        x = note.sceneBoundingRect().left()
        made = 0
        for src in sources:
            card = self.make_formula_card(src)
            if card is None:
                continue
            card.setPos(QPointF(x, y))
            self.undo_stack.push(AddNodeCommand(self, card, "Lägg till formel"))
            y += card.sceneBoundingRect().height() + 10
            made += 1
        return made

    # ----- djupordning -----
    def layer_stack(self, layer: int) -> list:
        """Objekten i ett lager, underst först (verklig ritordning)."""
        return [it for it in self.scene().items(Qt.SortOrder.AscendingOrder) if z_layer_of(it) == layer]

    def apply_layer_order(self, layer: int, ordered: list):
        items = [it for it in ordered if it.scene() is self.scene()]
        for rank, it in enumerate(items):
            it.setZValue(z_for_rank(layer, rank, len(items)))

    def normalize_z(self):
        for layer in Z_LAYER_BANDS:
            self.apply_layer_order(layer, self.layer_stack(layer))

    def place_on_top(self, items: list):
        """Lägger nya objekt överst i sina lager, i given ordning."""
        for it in items:
            layer = z_layer_of(it)
            if layer is None:
                continue
            start, span = Z_LAYER_BANDS[layer]
            it.setZValue(start + span * 0.999)
        # Samma z → senast inlagda hamnar överst; numrera om till jämna steg.
        self.normalize_z()

    def arrangeable_selection(self) -> list:
        return [it for it in self.scene().selectedItems() if z_layer_of(it) is not None]

    def arrange_items(self, items: list, mode: str):
        """mode: front | back | forward | backward. Ett ångrabart steg."""
        by_layer: dict[int, set] = {}
        for it in items:
            layer = z_layer_of(it)
            if layer is not None and it.scene() is self.scene():
                by_layer.setdefault(layer, set()).add(it)
        changes = []
        for layer, sel in sorted(by_layer.items()):
            before = self.layer_stack(layer)
            order = list(before)
            if mode == "front":
                order = [i for i in order if i not in sel] + [i for i in order if i in sel]
            elif mode == "back":
                order = [i for i in order if i in sel] + [i for i in order if i not in sel]
            elif mode == "forward":
                for i in range(len(order) - 1, -1, -1):
                    cur = order[i]
                    if cur not in sel:
                        continue
                    rect = cur.sceneBoundingRect()
                    for j in range(i + 1, len(order)):
                        if order[j] not in sel and order[j].sceneBoundingRect().intersects(rect):
                            order.insert(j, order.pop(i))
                            break
            elif mode == "backward":
                for i in range(len(order)):
                    cur = order[i]
                    if cur not in sel:
                        continue
                    rect = cur.sceneBoundingRect()
                    for j in range(i - 1, -1, -1):
                        if order[j] not in sel and order[j].sceneBoundingRect().intersects(rect):
                            order.insert(j, order.pop(i))
                            break
            if order != before:
                changes.append((layer, before, order))
        if changes:
            labels = {"front": "Flytta överst", "back": "Flytta underst",
                      "forward": "Flytta fram", "backward": "Flytta bak"}
            self.undo_stack.push(ZOrderCommand(self, changes, labels.get(mode, "Ändra ordning")))

    def arrange_selected(self, mode: str):
        self.arrange_items(self.arrangeable_selection(), mode)

    def _add_arrange_menu(self, menu, node=None):
        """Lägger till 'Ordna'-undermenyn. Returnerar {action: (mode, items)}."""
        targets = self.arrangeable_selection()
        if node is not None and node not in targets:
            targets = [node]
        if not targets:
            return {}
        sub = menu.addMenu("Ordna (djup)")
        out = {}
        for label, mode in (("Flytta fram\tAlt+↑", "forward"), ("Flytta bak\tAlt+↓", "backward"),
                            ("Flytta överst\tAlt+Skift+↑", "front"), ("Flytta underst\tAlt+Skift+↓", "back")):
            out[sub.addAction(label)] = (mode, targets)
        return out

    def add_note_card(self, text=DEFAULT_NOTE_TEXT, pos=None, tags=None, source=None, edit=False):
        if pos is None:
            pos = self.mapToScene(self.viewport().rect().center())
        if self.snap_to_grid:
            pos = _snap_point(pos)
        note = NoteCard(text=text, bg_color=self.active_note_color, tags=tags, source=source)
        note.setPos(pos)
        self.undo_stack.push(AddNodeCommand(self, note, "Lägg till textlapp"))
        if edit:
            QTimer.singleShot(0, lambda: note.scene() is not None and self.start_note_edit(note))
        return note

    TICK_SPACING = 128.0

    def add_timeline(self, pos: QPointF | None = None, count: int = 5, bg: str = "", fg: str = "",
                     vertical: bool = False):
        count = max(1, int(count))
        width = max(TimelineItem.MIN_W, count * self.TICK_SPACING)
        if pos is None:
            half = min(width, 900.0) / 2.0
            pos = self.mapToScene(self.viewport().rect().center()) - (QPointF(0.0, half) if vertical else QPointF(half, 0.0))
        if self.snap_to_grid:
            pos = _snap_point(pos)
        tl = TimelineItem(width=width, fracs=[(i + 0.5) / count for i in range(count)], bg=bg, fg=fg, vertical=vertical)
        tl.setPos(pos)
        self.undo_stack.push(AddNodeCommand(self, tl, "Lägg till tidslinje"))
        return tl

    def new_timeline_dialog(self, pos: QPointF | None = None):
        res = TimelineDialog.get_full(self, 5, None, None, False, False)
        if res:
            return self.add_timeline(pos, res[0], res[1], res[2], res[3])
        return None

    def edit_timeline_dialog(self, timeline: TimelineItem):
        res = TimelineDialog.get_full(self, len(timeline.ticks), timeline.bg, timeline.fg, True, timeline.vertical)
        if res:
            order = sorted(timeline.ticks, key=lambda t: t.frac)
            if res[0] < len(order) and not self._confirm_tick_loss(order[res[0]:]):
                return
            self.apply_timeline_settings(timeline, *res)

    def _confirm_tick_loss(self, ticks: list) -> bool:
        """Varnar när ticks som tas bort har text eller trådar. Returnerar False om användaren avbryter."""
        labels = [t for t in ticks if t.label]
        threads = {id(l) for t in ticks for l in t.lines}
        if not labels and not threads:
            return True
        parts = []
        if labels:
            parts.append(f"{len(labels)} tick(s) med text")
        if threads:
            parts.append(f"{len(threads)} tråd(ar)")
        box = QMessageBox.question(
            self, "Ta bort ticks?",
            f"{len(ticks)} tick(s) längst till höger/nederst tas bort, bland dem {' och '.join(parts)}.\n\n"
            "Texten på tickarna försvinner och trådarna som sitter på dem tas bort. Lapparna och korten som "
            "trådarna ledde till finns kvar.\n\nDu kan ångra med Ctrl+Z. Fortsätta?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No)
        return box == QMessageBox.StandardButton.Yes

    def apply_timeline_settings(self, timeline: TimelineItem, count: int, bg: str, fg: str,
                                vertical: bool | None = None):
        """Ändrar antal ticks, bakgrund och textfärg i ett ångrabart steg.
        Fler ticks: jämnt fördelade tickar får samma avstånd och linjen förlängs; annars fylls de största luckorna.
        Färre ticks: de längst till höger tas bort (med sina trådar)."""
        count = max(1, int(count))
        bg, fg = normalize_math_bg(bg), normalize_math_fg(fg)
        order = sorted(timeline.ticks, key=lambda t: t.frac)
        n = len(order)
        before = timeline.snapshot()
        vertical = timeline.vertical if vertical is None else bool(vertical)
        if count == n and bg == timeline.bg and fg == timeline.fg and vertical == timeline.vertical:
            return
        xs = [t.axis_pos() for t in order]
        new_w = timeline.width
        extra_px: list[float] = []
        if count > n:
            gaps = [b - a for a, b in zip(xs, xs[1:])]
            even = n >= 2 and max(gaps) - min(gaps) < 1.5
            if even:
                step = gaps[0]
                new_w = timeline.width + (count - n) * step
                extra_px = [xs[-1] + step * (k + 1) for k in range(count - n)]
            else:
                pts = [0.0] + xs + [timeline.width]
                for _k in range(count - n):
                    i = max(range(len(pts) - 1), key=lambda j: pts[j + 1] - pts[j])
                    extra_px.append((pts[i] + pts[i + 1]) / 2.0)
                    pts.insert(i + 1, extra_px[-1])
        keep = order[:count] if count < n else order
        if count < n:                      # linjen kortas så att samma marginal finns efter sista kvarvarande tick
            new_w = max(TimelineItem.MIN_W, xs[count - 1] + (timeline.width - xs[-1]))
        after = dict(before, w=new_w, bg=bg, fg=fg, vert=vertical,
                     fracs=[(t, t.axis_pos() / new_w) for t in keep])
        self.undo_stack.beginMacro("Ändra tidslinje")
        for t in order[count:]:
            if t.lines:
                self.undo_stack.push(RemoveItemsCommand(self, [], list(t.lines)))
            self.undo_stack.push(TickMembershipCommand(self, timeline, t, False))
        after["fracs"] = [(t, f) for t, f in after["fracs"]]
        self.undo_stack.push(TimelineStateCommand(self, timeline, before, after, "Ändra tidslinje"))
        for px in extra_px:
            tick = TimelineTick(timeline, px / new_w)
            timeline.detach_tick(tick)
            self.undo_stack.push(TickMembershipCommand(self, timeline, tick, True))
        self.undo_stack.endMacro()

    def edit_tick_label(self, tick: TimelineTick):
        text, ok = QInputDialog.getText(self, "Text på tickan", "Text (t.ex. årtal):", text=tick.label)
        if ok and text.strip() != tick.label:
            self.undo_stack.push(TickLabelCommand(self, tick, tick.label, text.strip()))

    def _tick_step(self, timeline: TimelineItem) -> float:
        """Vanligt avstånd mellan ticks (medianen), eller standardavståndet om det finns färre än två."""
        xs = sorted(t.axis_pos() for t in timeline.ticks)
        gaps = sorted(b - a for a, b in zip(xs, xs[1:]) if b - a > 1.0)
        return gaps[len(gaps) // 2] if gaps else self.TICK_SPACING

    def add_tick(self, timeline: TimelineItem, scene_coord: float):
        """Lägger till en tick där man klickade. Ticks till höger/nedanför flyttas ett tick-avstånd och linjen förlängs lika mycket.
        scene_coord: läget längs tidslinjen i scenen (x för vågrät, y för lodrät)."""
        origin = timeline.scenePos().y() if timeline.vertical else timeline.scenePos().x()
        px = min(max(scene_coord - origin, 0.0), timeline.width)
        step = self._tick_step(timeline)
        new_w = timeline.width + step
        before = timeline.snapshot()
        after = dict(before, w=new_w,         # ticks till höger om den nya flyttas så att det blir plats
                     fracs=[(t, (t.axis_pos() + (step if t.axis_pos() > px else 0.0)) / new_w) for t in timeline.ticks])
        tick = TimelineTick(timeline, px / new_w)
        timeline.detach_tick(tick)                 # läggs in via kommandot (ångrabart)
        self.undo_stack.beginMacro("Lägg till tick")
        self.undo_stack.push(TimelineStateCommand(self, timeline, before, after, "Förläng tidslinjen"))
        self.undo_stack.push(TickMembershipCommand(self, timeline, tick, True))
        self.undo_stack.endMacro()
        return tick

    def remove_tick(self, timeline: TimelineItem, tick: TimelineTick):
        """Tar bort tickan (och trådarna på den). Platsen den hade stängs: ticks efter den flyttas ett tick-avstånd
        bakåt och linjen kortas lika mycket."""
        if len(timeline.ticks) <= 1:
            return False
        order = sorted(timeline.ticks, key=lambda t: t.axis_pos())
        i = order.index(tick)
        slot = (order[i + 1].axis_pos() - tick.axis_pos()) if i + 1 < len(order) \
            else (tick.axis_pos() - order[i - 1].axis_pos())
        new_w = max(TimelineItem.MIN_W, timeline.width - slot)
        slot = timeline.width - new_w
        before = timeline.snapshot()
        after = dict(before, w=new_w,
                     fracs=[(t, (t.axis_pos() - (slot if t.axis_pos() > tick.axis_pos() else 0.0)) / new_w)
                            for t in order if t is not tick])
        self.undo_stack.beginMacro("Ta bort tick")
        if tick.lines:
            self.undo_stack.push(RemoveItemsCommand(self, [], list(tick.lines)))
        self.undo_stack.push(TickMembershipCommand(self, timeline, tick, False))
        self.undo_stack.push(TimelineStateCommand(self, timeline, before, after, "Korta tidslinjen"))
        self.undo_stack.endMacro()
        return True

    def set_timeline_color(self, timeline: TimelineItem, color: str):
        before = timeline.snapshot()
        after = dict(before, color=QColor(color).name())
        if after["color"] != before["color"]:
            self.undo_stack.push(TimelineStateCommand(self, timeline, before, after, "Tidslinjens färg"))

    def even_out_timeline(self, timeline: TimelineItem):
        before = timeline.snapshot()
        after = timeline.even_state()
        if [f for _t, f in before["fracs"]] != [f for _t, f in after["fracs"]] or \
                [t for t, _f in before["fracs"]] != [t for t, _f in after["fracs"]]:
            self.undo_stack.push(TimelineStateCommand(self, timeline, before, after, "Jämna ut ticks"))

    def _open_timeline_menu(self, timeline: TimelineItem, tick, scene_pos: QPointF, global_pos: QPoint):
        menu = QMenu(self)
        act_edit = menu.addAction("Redigera tidslinje… (antal ticks, färger)")
        act_label = menu.addAction("Redigera text på tickan…")
        act_label.setEnabled(tick is not None)
        menu.addSeparator()
        act_add = menu.addAction("Lägg till tick här")
        act_del = menu.addAction("Ta bort den här tickan")
        act_del.setEnabled(tick is not None and len(timeline.ticks) > 1)
        act_even = menu.addAction("Jämna ut avståndet mellan ticks")
        act_color = menu.addAction("Färg på tidslinjen…")
        menu.addSeparator()
        act_remove = menu.addAction("Ta bort tidslinjen")
        arrange = self._add_arrange_menu(menu, timeline)
        chosen = menu.exec(global_pos)
        if chosen is None:
            return
        if chosen in arrange:
            mode, targets = arrange[chosen]
            self.arrange_items(targets, mode)
        elif chosen == act_edit:
            self.edit_timeline_dialog(timeline)
        elif chosen == act_label and tick is not None:
            self.edit_tick_label(tick)
        elif chosen == act_add:
            self.add_tick(timeline, scene_pos.y() if timeline.vertical else scene_pos.x())
        elif chosen == act_del and tick is not None:
            if self._confirm_tick_loss([tick]):
                self.remove_tick(timeline, tick)
        elif chosen == act_even:
            self.even_out_timeline(timeline)
        elif chosen == act_color:
            c = QColorDialog.getColor(timeline.color, self, "Välj färg på tidslinjen")
            if c.isValid():
                self.set_timeline_color(timeline, c.name())
        elif chosen == act_remove:
            self.undo_stack.push(RemoveItemsCommand(self, [timeline], []))

    def add_group_frame(self, title="Grupp", pos=None, width=420.0, height=300.0):
        if pos is None:
            pos = self.mapToScene(self.viewport().rect().center()) - QPointF(width / 2.0, height / 2.0)
        if self.snap_to_grid:
            pos = _snap_point(pos)
        frame = GroupFrame(title=title, width=width, height=height, border_color=self.active_group_color.name())
        frame.setPos(pos)
        self.undo_stack.push(AddNodeCommand(self, frame, "Lägg till ram"))

    def align_selected(self, mode: str):
        selected = [
            it for it in self.scene().selectedItems()
            if isinstance(it, (NoteCard, ImageCard, GroupFrame))
        ]
        if len(selected) < 2:
            return

        rects = [(it, it.sceneBoundingRect()) for it in selected]
        moves = []

        if mode == "left":
            target_x = min(r.left() for _, r in rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x() + (target_x - r.left()), it.pos().y())
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))
        elif mode == "right":
            target_x = max(r.right() for _, r in rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x() + (target_x - r.right()), it.pos().y())
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))
        elif mode == "hcenter":
            avg_cx = sum(r.center().x() for _, r in rects) / len(rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x() + (avg_cx - r.center().x()), it.pos().y())
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))
        elif mode == "top":
            target_y = min(r.top() for _, r in rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x(), it.pos().y() + (target_y - r.top()))
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))
        elif mode == "bottom":
            target_y = max(r.bottom() for _, r in rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x(), it.pos().y() + (target_y - r.bottom()))
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))
        elif mode == "vcenter":
            avg_cy = sum(r.center().y() for _, r in rects) / len(rects)
            for it, r in rects:
                new_p = QPointF(it.pos().x(), it.pos().y() + (avg_cy - r.center().y()))
                if self.snap_to_grid:
                    new_p = _snap_point(new_p)
                moves.append((it, it.pos(), new_p))

        actual_moves = [(it, old_p, new_p) for it, old_p, new_p in moves if old_p != new_p]
        if actual_moves:
            self.undo_stack.push(MoveNodesCommand(actual_moves, "Justera kort"))
            self.notify_board_changed()

    def copy_selected(self):
        selected = self.scene().selectedItems()
        nodes = [it for it in selected if isinstance(it, (NoteCard, ImageCard, GroupFrame, TimelineItem))]
        if not nodes:
            return

        image_cards = [it for it in nodes if isinstance(it, ImageCard)]
        if len(image_cards) == 1 and len(nodes) == 1:
            QApplication.clipboard().setPixmap(image_cards[0].pixmap())

        pen_style_map = {
            Qt.PenStyle.SolidLine: "solid",
            Qt.PenStyle.DashLine: "dash",
            Qt.PenStyle.DotLine: "dot"
        }

        serialized_nodes = []
        node_set = set(nodes)
        for it in nodes:
            if isinstance(it, TimelineItem):
                node_set.update(it.ticks)
        for it in nodes:
            if isinstance(it, TimelineItem):
                serialized_nodes.append({
                    "kind": "timeline",
                    "old_id": it.timeline_id,
                    "x": it.pos().x(),
                    "y": it.pos().y(),
                    "width": it.width,
                    "color": it.color.name(),
                    "bg": it.bg,
                    "fg": it.fg,
                    "vertical": it.vertical,
                    "ticks": [{"old_id": t.node_id, "f": t.frac, "label": t.label} for t in it.ticks],
                })
            elif isinstance(it, ImageCard):
                serialized_nodes.append({
                    "kind": "image",
                    "old_id": it.node_id,
                    "x": it.pos().x(),
                    "y": it.pos().y(),
                    "title": it.title,
                    "tags": list(it.tags),
                    "scale": it.scale(),
                    "latex": it.latex,
                    "text_src": it.text_src,
                    "latex_bg": it.latex_bg,
                    "latex_fg": it.latex_fg,
                    "latex_pt": it.latex_pt,
                    "image_b64": base64.b64encode(it.png_bytes()).decode("ascii"),
                    **({"gif_b64": base64.b64encode(it.gif_bytes).decode("ascii")} if it.gif_bytes else {}),
                })
            elif isinstance(it, NoteCard):
                serialized_nodes.append({
                    "kind": "note",
                    "old_id": it.node_id,
                    "x": it.pos().x(),
                    "y": it.pos().y(),
                    "text": it.text_item.toPlainText(),
                    "color": it.bg_color.name(),
                    "tags": list(it.tags),
                    "source": it.source,
                    "w": it.width,
                    "h": it.min_height,
                })
            elif isinstance(it, GroupFrame):
                serialized_nodes.append({
                    "kind": "group",
                    "old_id": it.group_id,
                    "x": it.pos().x(),
                    "y": it.pos().y(),
                    "title": it.title,
                    "width": it.width,
                    "height": it.height,
                    "color": it.border_color.name(),
                })

        serialized_lines = []
        seen_lines: set[int] = set()
        for it in nodes:
            for line in getattr(it, "lines", []):
                lid = id(line)
                if lid not in seen_lines and line.item1 in node_set and line.item2 in node_set:
                    seen_lines.add(lid)
                    serialized_lines.append({
                        "from_old_id": _get_item_id(line.item1),
                        "to_old_id": _get_item_id(line.item2),
                        "color": line.color.name(),
                        "style": pen_style_map.get(line.pen_style, "solid"),
                        "arrow": line.arrow_mode,
                    })

        CorkboardView._internal_clipboard = {
            "nodes": serialized_nodes,
            "lines": serialized_lines,
        }

    def paste_clipboard(self, target_pos: QPointF | None = None):
        clip = QApplication.clipboard()
        mime = clip.mimeData()
        qimg = clip.image()
        qpix = clip.pixmap()

        has_system_image = (not qimg.isNull()) or (not qpix.isNull()) or (mime and mime.hasImage())

        internal = CorkboardView._internal_clipboard
        if internal and internal.get("nodes") and not (
                has_system_image and not (mime and mime.hasFormat("application/x-corkboard-internal"))):
            offset = QPointF(32, 32)
            id_map = {}
            new_items = []

            for nd in internal["nodes"]:
                pos = QPointF(nd["x"] + offset.x(), nd["y"] + offset.y())
                if self.snap_to_grid:
                    pos = _snap_point(pos)
                kind = nd["kind"]
                if kind == "image":
                    card = ImageCard(None, tags=nd.get("tags", []), title=nd.get("title", ""),
                                     scale=nd.get("scale", 1.0), png=base64.b64decode(nd["image_b64"]))
                    card.latex = nd.get("latex") or None
                    card.text_src = nd["text_src"] if isinstance(nd.get("text_src"), str) else None
                    card.latex_bg = normalize_math_bg(nd.get("latex_bg"))
                    card.latex_fg = normalize_math_fg(nd.get("latex_fg"))
                    card.latex_pt = float(nd.get("latex_pt") or 18.0)
                    if nd.get("gif_b64"):
                        try:
                            card.set_gif(base64.b64decode(nd["gif_b64"]))
                        except Exception:
                            pass
                    card.setPos(pos)
                    new_items.append(card)
                    id_map[nd["old_id"]] = card
                elif kind == "note":
                    note = NoteCard(text=nd.get("text", ""), bg_color=nd.get("color", "#e8c547"), tags=nd.get("tags", []),
                                    source=nd.get("source"))
                    if nd.get("w") or nd.get("h"):
                        note.set_size(float(nd.get("w") or note.width), float(nd.get("h") or note.min_height))
                    note.setPos(pos)
                    new_items.append(note)
                    id_map[nd["old_id"]] = note
                elif kind == "timeline":
                    tl = TimelineItem(width=nd.get("width", 640.0), color=nd.get("color", "#e2e6ed"),
                                      fracs=[float(t["f"]) for t in nd.get("ticks", [])] or None,
                                      bg=nd.get("bg", ""), fg=nd.get("fg", ""), vertical=bool(nd.get("vertical")))
                    for tick, td in zip(tl.ticks, nd.get("ticks", [])):
                        tick.label = td.get("label", "") or ""
                        id_map[td["old_id"]] = tick
                    tl.setPos(pos)
                    new_items.append(tl)
                    id_map[nd["old_id"]] = tl
                elif kind == "group":
                    grp = GroupFrame(
                        title=nd.get("title", "Grupp"),
                        width=nd.get("width", 420.0),
                        height=nd.get("height", 300.0),
                        border_color=nd.get("color", "#5b8def")
                    )
                    grp.setPos(pos)
                    new_items.append(grp)
                    id_map[nd["old_id"]] = grp

            style_map = {
                "solid": Qt.PenStyle.SolidLine,
                "dash": Qt.PenStyle.DashLine,
                "dot": Qt.PenStyle.DotLine
            }
            new_lines = []
            for ld in internal.get("lines", []):
                n1 = id_map.get(ld["from_old_id"])
                n2 = id_map.get(ld["to_old_id"])
                if n1 and n2:
                    new_lines.append(ConnectionLine(
                        n1, n2,
                        color=ld.get("color", "#e05a47"),
                        pen_style=style_map.get(ld.get("style", "solid"), Qt.PenStyle.SolidLine),
                        arrow_mode=ld.get("arrow", "none")
                    ))

            if new_items:
                self.undo_stack.push(AddPasteCommand(self, new_items, new_lines))
                return

        if has_system_image:
            pixmap = QPixmap.fromImage(qimg) if not qimg.isNull() else qpix
            if not pixmap.isNull():
                shrink = min(1.0, 360.0 / pixmap.width())
                pos = target_pos or self.mapToScene(self.viewport().rect().center())
                if self.snap_to_grid:
                    pos = _snap_point(pos)
                card = ImageCard(pixmap, title="Inklistrad bild", scale=shrink)
                card.setPos(pos)
                self.undo_stack.push(AddNodeCommand(self, card, "Klistra in bild"))

    def delete_selected_items(self):
        selected = self.scene().selectedItems()
        nodes = [item for item in selected if isinstance(item, (ImageCard, NoteCard, GroupFrame, DrawItem, TimelineItem))]
        lines = [item for item in selected if isinstance(item, ConnectionLine)]
        if nodes or lines:
            self.undo_stack.push(RemoveItemsCommand(self, nodes, lines))

    def keyPressEvent(self, event):
        focus_item = self.scene().focusItem()
        if isinstance(focus_item, QGraphicsTextItem):
            super().keyPressEvent(event)
            return

        if event.matches(QKeySequence.StandardKey.Copy):
            self.copy_selected()
            event.accept()
            return

        if event.matches(QKeySequence.StandardKey.Paste):
            self.paste_clipboard()
            event.accept()
            return

        if event.key() == Qt.Key.Key_Space and not event.isAutoRepeat():
            self._space_held = True
            if not self._is_panning:
                self.viewport().setCursor(Qt.CursorShape.OpenHandCursor)
            event.accept()
            return

        if event.key() in (Qt.Key.Key_Delete, Qt.Key.Key_Backspace):
            self.delete_selected_items()
            return

        if event.key() == Qt.Key.Key_Escape and self.tool != "select":
            self.tool_reset_cb() if getattr(self, "tool_reset_cb", None) else self.set_tool("select")
            event.accept()
            return

        super().keyPressEvent(event)

    def keyReleaseEvent(self, event):
        if event.key() == Qt.Key.Key_Space and not event.isAutoRepeat():
            self._space_held = False
            if self._pan_source == "space":
                self._is_panning = False
                self._pan_source = None
                self._last_pan_pos = None
            self.viewport().setCursor(Qt.CursorShape.ArrowCursor)
            event.accept()
            return
        super().keyReleaseEvent(event)

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls() or event.mimeData().hasImage():
            event.acceptProposedAction()

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls() or event.mimeData().hasImage():
            event.acceptProposedAction()

    def dropEvent(self, event):
        pos = self.mapToScene(event.position().toPoint())
        added = False
        if event.mimeData().hasUrls():
            for idx, url in enumerate(event.mimeData().urls()):
                file_path = url.toLocalFile()
                if file_path.lower().endswith(IMAGE_EXTS):
                    loaded = load_image_file(file_path)
                    pixmap = QPixmap.fromImage(loaded) if loaded is not None else QPixmap()
                    if not pixmap.isNull():
                        title = os.path.basename(file_path)
                        card = ImageCard(pixmap, title=title, scale=min(1.0, 250.0 / pixmap.width()))
                        if file_path.lower().endswith(".gif"):
                            try:
                                with open(file_path, "rb") as gf:
                                    card.set_gif(gf.read())
                            except OSError:
                                pass
                        card_pos = pos + QPointF(idx * 24, idx * 24)
                        if self.snap_to_grid:
                            card_pos = _snap_point(card_pos)
                        card.setPos(card_pos)
                        self.undo_stack.push(AddNodeCommand(self, card, "Lägg till bild"))
                        added = True
        elif event.mimeData().hasImage():
            qimg = QImage(event.mimeData().imageData())
            if not qimg.isNull():
                pm = QPixmap.fromImage(qimg)
                card = ImageCard(pm, title="Släppt bild", scale=min(1.0, 300.0 / pm.width()))
                if self.snap_to_grid:
                    pos = _snap_point(pos)
                card.setPos(pos)
                self.undo_stack.push(AddNodeCommand(self, card, "Lägg till bild"))
                added = True
        if added:
            event.acceptProposedAction()

    def get_node_at(self, scene_pos: QPointF):
        for item in self.scene().items(scene_pos):
            if isinstance(item, (ImageCard, NoteCard)):
                return item
            if isinstance(item, QGraphicsTextItem) and isinstance(item.parentItem(), NoteCard):
                return item.parentItem()
        return None

    def get_connectable_at(self, scene_pos: QPointF):
        """Returnerar ett kort i första hand eller en grupp (ej på resize-handtag) för trådar."""
        hit_frame = None
        self._last_snap = False
        for item in self.scene().items(scene_pos):
            if isinstance(item, (ImageCard, NoteCard, TimelineTick)):
                return item
            if isinstance(item, TimelineItem) and item.ticks:          # själva linjen: fäst vid närmaste tick
                local = item.mapFromScene(scene_pos)
                d = local.y() if item.vertical else local.x()
                self._last_snap = True
                return min(item.ticks, key=lambda t: abs(t.axis_pos() - d))
            if isinstance(item, QGraphicsTextItem) and isinstance(item.parentItem(), NoteCard):
                return item.parentItem()
            if isinstance(item, GroupFrame) and hit_frame is None:
                if item._hit_resize_handle(item.mapFromScene(scene_pos)) is None:
                    hit_frame = item
        return hit_frame

    def contextMenuEvent(self, event):
        # Högerklick, trådar och klipp hanteras i mus­händelserna. Plattformens egna
        # kontextmenyhändelse (som kommer när man släpper högerknappen) ska inte visa något.
        event.accept()

    def start_note_edit(self, note):
        """Startar redigering av en lapp med markören sist i texten (nya lappar är tomma)."""
        self._clear_active_note_edit()
        note.text_item.setTextInteractionFlags(Qt.TextInteractionFlag.TextEditorInteraction)
        self.setFocus()
        note.text_item.setFocus(Qt.FocusReason.MouseFocusReason)
        cur = note.text_item.textCursor()
        cur.movePosition(QTextCursor.MoveOperation.End)
        note.text_item.setTextCursor(cur)
        self._active_editing_note = note

    def _clear_active_note_edit(self):
        if self._active_editing_note is not None:
            self._active_editing_note.text_item.end_editing()
            self._active_editing_note.text_item.clearFocus()
            self._active_editing_note = None

    def mousePressEvent(self, event):
        view_pos = event.position().toPoint()
        scene_pos = self.mapToScene(view_pos)

        mgr = self.link_mgr
        if mgr is not None and mgr.pick is not None and event.button() in (
                Qt.MouseButton.LeftButton, Qt.MouseButton.RightButton):
            # pekläge: nästa klick på en textlapp blir länkmål
            if event.button() == Qt.MouseButton.LeftButton:
                target = self.get_node_at(scene_pos)
                if isinstance(target, NoteCard):
                    mgr.handle_pick_click(target)
                else:
                    mgr.hint("Klicka på en textlapp (Esc avbryter).")
            else:
                mgr.cancel_pick("Länkningen avbröts.")
            self._swallow_release = True
            event.accept()
            return

        clicked_item = self.itemAt(view_pos)
        if not isinstance(clicked_item, QGraphicsTextItem):
            self._clear_active_note_edit()
        elif isinstance(clicked_item.parentItem(), NoteCard):
            if self._active_editing_note is not None and self._active_editing_note is not clicked_item.parentItem():
                self._clear_active_note_edit()                  # den förra lappens markering ska inte bli kvar
            self._active_editing_note = clicked_item.parentItem()

        if event.button() == Qt.MouseButton.MiddleButton or (
            event.button() == Qt.MouseButton.LeftButton
            and self._space_held
            and not isinstance(self.scene().focusItem(), QGraphicsTextItem)
        ):
            self.setDragMode(QGraphicsView.DragMode.NoDrag)
            self._is_panning = True
            self._pan_source = "middle" if event.button() == Qt.MouseButton.MiddleButton else "space"
            self._last_pan_pos = view_pos
            self.viewport().setCursor(Qt.CursorShape.ClosedHandCursor)
            event.accept()
            return

        if self.tool != "select" and event.button() == Qt.MouseButton.LeftButton:
            self.setDragMode(QGraphicsView.DragMode.NoDrag)
            self._begin_draw(scene_pos)
            event.accept()
            return

        if event.button() == Qt.MouseButton.RightButton:
            self.setDragMode(QGraphicsView.DragMode.NoDrag)
            self._right_press_pos = view_pos
            # markerad tidslinje: noteras innan scenen avmarkerar vid klick på tom yta
            self._rc_timeline = next((s for s in self.scene().selectedItems()
                                      if isinstance(s, TimelineItem) and s.sceneBoundingRect().contains(scene_pos)), None)
            if event.modifiers() & Qt.KeyboardModifier.ControlModifier:
                self.right_drag_mode = "cut"
                self.last_cut_pos = scene_pos
                return

            clicked_connectable = self.get_connectable_at(scene_pos)
            if clicked_connectable:
                self.right_drag_mode = "connect"
                self.start_card = clicked_connectable
                self._press_snapped = self._last_snap
                start_center = _conn_rect(clicked_connectable).center()

                self.temp_line = QGraphicsLineItem(QLineF(start_center, scene_pos))
                self.temp_line.setPen(QPen(self.active_color, 2.2, self.active_pen_style))
                self.temp_line.setZValue(10)
                self.scene().addItem(self.temp_line)
                return

        elif event.button() == Qt.MouseButton.LeftButton:
            hit_card_or_text = self.get_node_at(scene_pos)
            hit_frame = None
            for it in self.scene().items(scene_pos):
                if isinstance(it, GroupFrame):
                    hit_frame = it
                    break

            if hit_frame is not None and hit_frame._hit_resize_handle(hit_frame.mapFromScene(scene_pos)) is not None:
                self.setDragMode(QGraphicsView.DragMode.NoDrag)
                super().mousePressEvent(event)
                return

            if hit_card_or_text is None and not (event.modifiers() & (Qt.KeyboardModifier.ShiftModifier | Qt.KeyboardModifier.ControlModifier)):
                self.setDragMode(QGraphicsView.DragMode.RubberBandDrag if hit_frame is None else QGraphicsView.DragMode.NoDrag)
            else:
                self.setDragMode(QGraphicsView.DragMode.NoDrag)

            super().mousePressEvent(event)

            movable_selected = [
                item for item in self.scene().selectedItems()
                if isinstance(item, (ImageCard, NoteCard, GroupFrame, DrawItem, TimelineItem))
            ]
            self._drag_start_positions = {item: item.pos() for item in movable_selected}
            self._frame_followers = {}

            for item in movable_selected:
                if isinstance(item, GroupFrame):
                    followers = [
                        (c, c.pos()) for c in item.contained_cards()
                        if c not in self._drag_start_positions
                    ]
                    self._frame_followers[item] = followers
            return

        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        view_pos = event.position().toPoint()
        scene_pos = self.mapToScene(view_pos)

        if self._is_panning and self._last_pan_pos is not None:
            delta = view_pos - self._last_pan_pos
            self._last_pan_pos = view_pos
            self.horizontalScrollBar().setValue(self.horizontalScrollBar().value() - delta.x())
            self.verticalScrollBar().setValue(self.verticalScrollBar().value() - delta.y())
            self.ensure_scene_bounds()
            event.accept()
            return

        if self._draw_state is not None or self._erase_state is not None:
            self._update_draw(scene_pos, bool(event.modifiers() & Qt.KeyboardModifier.ShiftModifier))
            event.accept()
            return

        if self.right_drag_mode == "connect" and self.temp_line:
            start_center = _conn_rect(self.start_card).center()
            self.temp_line.setLine(QLineF(start_center, scene_pos))
            return

        elif self.right_drag_mode == "cut" and self.last_cut_pos:
            cut_segment = QLineF(self.last_cut_pos, scene_pos)
            self.cut_intersecting_lines(cut_segment)
            self.last_cut_pos = scene_pos
            return

        super().mouseMoveEvent(event)

        if (event.buttons() & Qt.MouseButton.LeftButton) and self._frame_followers:
            for frame, followers in self._frame_followers.items():
                start_f_pos = self._drag_start_positions.get(frame)
                if start_f_pos is not None:
                    delta = frame.pos() - start_f_pos
                    for card, start_c_pos in followers:
                        card.setPos(start_c_pos + delta)

    def mouseReleaseEvent(self, event):
        view_pos = event.position().toPoint()

        if self._swallow_release and event.button() in (Qt.MouseButton.LeftButton, Qt.MouseButton.RightButton):
            self._swallow_release = False
            event.accept()
            return

        if event.button() == Qt.MouseButton.LeftButton and (
                self._draw_state is not None or self._erase_state is not None):
            self._finish_draw()
            event.accept()
            return

        if self._is_panning and (
            (self._pan_source == "middle" and event.button() == Qt.MouseButton.MiddleButton)
            or (self._pan_source == "space" and event.button() == Qt.MouseButton.LeftButton)
        ):
            self._is_panning = False
            self._pan_source = None
            self._last_pan_pos = None
            self.viewport().setCursor(
                Qt.CursorShape.OpenHandCursor if self._space_held else Qt.CursorShape.ArrowCursor
            )
            event.accept()
            return

        if event.button() == Qt.MouseButton.RightButton:
            scene_pos = self.mapToScene(view_pos)
            was_click = (
                self._right_press_pos is not None
                and (view_pos - self._right_press_pos).manhattanLength() < 5
            )

            if self.right_drag_mode == "connect":
                if self.temp_line:
                    self.scene().removeItem(self.temp_line)
                    self.temp_line = None

                target_item = self.get_connectable_at(scene_pos)
                if was_click and isinstance(self.start_card, (NoteCard, ImageCard)):
                    self._open_node_context_menu(self.start_card, event.globalPosition().toPoint())
                elif was_click and isinstance(self.start_card, GroupFrame):
                    self._open_frame_context_menu(self.start_card, event.globalPosition().toPoint(), scene_pos)
                elif was_click and isinstance(self.start_card, TimelineTick):
                    self._open_timeline_menu(self.start_card.timeline,
                                             None if getattr(self, "_press_snapped", False) else self.start_card,
                                             scene_pos, event.globalPosition().toPoint())
                elif target_item and target_item != self.start_card:
                    self.create_connection(self.start_card, target_item)

                self.start_card = None

            elif was_click:
                hit_frame = None
                hit_tl = None
                for it in self.scene().items(scene_pos):
                    if isinstance(it, TimelineItem) and hit_tl is None:
                        hit_tl = it
                    if isinstance(it, GroupFrame):
                        hit_frame = it
                        break
                if hit_tl is None:                    # markerad tidslinje: hela dess yta ger tidslinjemenyn
                    hit_tl = getattr(self, "_rc_timeline", None)
                    if hit_tl is not None and hit_tl.scene() is not self.scene():
                        hit_tl = None
                if hit_tl is not None:
                    self._open_timeline_menu(hit_tl, None, scene_pos, event.globalPosition().toPoint())
                elif hit_frame is not None:
                    self._open_frame_context_menu(hit_frame, event.globalPosition().toPoint(), scene_pos)
                else:
                    self._open_board_context_menu(scene_pos, event.globalPosition().toPoint())

            self.right_drag_mode = None
            self.last_cut_pos = None
            self._right_press_pos = None
            self._rc_timeline = None
            return

        elif event.button() == Qt.MouseButton.LeftButton:
            super().mouseReleaseEvent(event)
            self.setDragMode(QGraphicsView.DragMode.NoDrag)

            all_moved_candidates = dict(self._drag_start_positions)
            for frame, followers in self._frame_followers.items():
                for card, start_c_pos in followers:
                    if card not in all_moved_candidates:
                        all_moved_candidates[card] = start_c_pos

            if self.snap_to_grid:
                for item, old_pos in all_moved_candidates.items():
                    if item.pos() != old_pos:
                        item.setPos(_snap_point(item.pos()))

            moves = [
                (item, old_pos, item.pos())
                for item, old_pos in all_moved_candidates.items()
                if item.pos() != old_pos
            ]

            if moves:
                self.undo_stack.push(MoveNodesCommand(moves))
                self.notify_board_changed()

            self._drag_start_positions.clear()
            self._frame_followers.clear()
            return

        super().mouseReleaseEvent(event)

    def _sync_gifs(self):
        sc = self.scene()
        if sc is None:
            return
        for it in sc.items():
            if isinstance(it, ImageCard) and it._movie is not None:
                it.sync_animation()

    def showEvent(self, event):
        super().showEvent(event)
        self._sync_gifs()

    def hideEvent(self, event):
        super().hideEvent(event)
        self._sync_gifs()

    def reduce_images(self, cards, max_side: int):
        cmd = ReduceImagesCommand(self, cards, max_side)
        if cmd.is_empty():
            QMessageBox.information(self, "Minska upplösning",
                                    f"Inga av bilderna är större än {max_side} px på långsidan.")
            return
        self.undo_stack.push(cmd)

    def _open_board_context_menu(self, scene_pos: QPointF, global_pos: QPoint):
        menu = QMenu(self)
        act_note = menu.addAction("Ny textlapp här")
        act_frame = menu.addAction("Ny grupp/ram här")
        act_paste = menu.addAction("Klistra in (Ctrl+V)")
        act_formula = menu.addAction("Ny formel här...")
        act_text = menu.addAction("Ny text här...")
        act_timeline = menu.addAction("Ny tidslinje här...")
        arrange = self._add_arrange_menu(menu)
        all_cards = [it for it in self.scene().items() if isinstance(it, ImageCard)]
        big = [c for c in all_cards if max(c.full_size()) > IMAGE_REDUCE_STEPS[-1]]
        reduce_actions = {}
        if big:
            menu.addSeparator()
            total = sum(c.approx_memory_mb() for c in all_cards)
            rm = menu.addMenu(f"Minska upplösning på alla bilder ({len(all_cards)} st, ~{total:.0f} MB i minnet)")
            reduce_actions = {rm.addAction(f"Högst {s} px på långsidan"): s for s in IMAGE_REDUCE_STEPS}
        chosen = menu.exec(global_pos)
        if chosen in arrange:
            mode, targets = arrange[chosen]
            self.arrange_items(targets, mode)
        elif chosen in reduce_actions:
            self.reduce_images(all_cards, reduce_actions[chosen])
        elif chosen == act_note:
            self.add_note_card(pos=scene_pos, edit=True)
        elif chosen == act_frame:
            self.add_group_frame(pos=scene_pos)
        elif chosen == act_formula:
            self.new_formula_dialog(scene_pos)
        elif chosen == act_text:
            self.new_text_dialog(scene_pos)
        elif chosen == act_timeline:
            self.new_timeline_dialog(scene_pos)
        elif chosen == act_paste:
            self.paste_clipboard(target_pos=scene_pos)

    def _open_frame_context_menu(self, frame: GroupFrame, global_pos: QPoint, scene_pos: QPointF | None = None):
        menu = QMenu(self)
        act_new_note = menu.addAction("Ny textlapp här")
        act_paste_here = menu.addAction("Klistra in här")
        menu.addSeparator()
        act_rename = menu.addAction("Byt rubrik...")
        color_menu = menu.addMenu("Färg")
        swatch_actions = {}
        for name, hex_code in GROUP_COLORS:
            pm = QPixmap(14, 14)
            pm.fill(QColor(hex_code))
            swatch_actions[color_menu.addAction(QIcon(pm), name)] = hex_code
        color_menu.addSeparator()
        act_custom = color_menu.addAction("Valfri färg...")
        act_resize = menu.addAction("Ändra storlek...")
        arrange = self._add_arrange_menu(menu, frame)
        act_delete = menu.addAction("Ta bort ram")
        chosen = menu.exec(global_pos)
        if scene_pos is None:
            scene_pos = frame.sceneBoundingRect().center()
        if chosen in arrange:
            mode, targets = arrange[chosen]
            self.arrange_items(targets, mode)
        elif chosen == act_new_note:
            self.add_note_card(pos=scene_pos, edit=True)
        elif chosen == act_paste_here:
            self.paste_clipboard(target_pos=scene_pos)
        elif chosen in swatch_actions:
            frame.set_color(swatch_actions[chosen])
            self.notify_board_changed()
        elif chosen == act_custom:
            col = QColorDialog.getColor(frame.border_color, self, "Välj gruppfärg")
            if col.isValid():
                frame.set_color(col.name())
                self.notify_board_changed()
        elif chosen == act_rename:
            new_title, ok = QInputDialog.getText(self, "Byt gruppnamn", "Rubrik:", text=frame.title)
            if ok and new_title.strip():
                frame.set_title(new_title)
                self.notify_board_changed()
        elif chosen == act_resize:
            w, ok1 = QInputDialog.getInt(self, "Bredd på ram", "Bredd (px):", int(frame.width), 180, 3000, 16)
            if ok1:
                h, ok2 = QInputDialog.getInt(self, "Höjd på ram", "Höjd (px):", int(frame.height), 140, 3000, 16)
                if ok2:
                    frame.set_size(float(w), float(h))
                    self.notify_board_changed()
        elif chosen == act_delete:
            self.undo_stack.push(RemoveItemsCommand(self, [frame], []))

    def _open_node_context_menu(self, node, global_pos):
        menu = QMenu(self)
        act_copy = menu.addAction("Kopiera (Ctrl+C)")
        act_tags = menu.addAction("Hantera taggar...")
        act_title = None
        act_orig = None
        act_anim = None
        reduce_actions = {}
        if isinstance(node, ImageCard):
            act_title = menu.addAction("Namnge bild...")
            fw, fh = node.full_size()
            act_orig = menu.addAction(f"Visa i originalstorlek ({fw}×{fh} px)")
            if node.gif_bytes is not None:
                act_anim = menu.addAction("Spela upp animationen" if node.anim_paused else "Pausa animationen")
            reduce_menu = menu.addMenu(f"Minska upplösning ({fw}×{fh} px, ~{node.approx_memory_mb():.0f} MB i minnet)")
            reduce_actions = {reduce_menu.addAction(f"Högst {s} px på långsidan"): s for s in IMAGE_REDUCE_STEPS}
        link_actions = {}
        act_make_link = None
        if isinstance(node, NoteCard) and self.link_mgr is not None:
            has_sel = node.text_item.textCursor().hasSelection()
            act_make_link = menu.addAction("Länka markerad text till lapp…" if has_sel
                                           else "Länka markerad text till lapp… (markera text i lappen först)")
            act_make_link.setEnabled(has_sel)
            for s, e, t in node.get_links()[:8]:
                txt = node.text_item.toPlainText()[s:e]
                txt = txt[:28] + "…" if len(txt) > 28 else txt
                link_actions[menu.addAction(f"Gå till länk: «{txt}»")] = ("go", t, None)
                link_actions[menu.addAction(f"Ta bort länk: «{txt}»")] = ("remove", t, s)
            for sid in node.link_from[:8]:
                label = self.link_mgr.describe(sid, incoming=True).replace("Länkad från ", "")
                link_actions[menu.addAction(f"Gå tillbaka till {label}")] = ("go", sid, None)
                link_actions[menu.addAction(f"Ta bort länken från {label}")] = ("remove_in", sid, None)
        act_source = None
        if isinstance(node, NoteCard) and node.source and self.source_cb is not None:
            act_source = menu.addAction(f"Gå till källan ({node.source.get('title', '')})")
        act_edit_formula = None
        act_note_formulas = None
        act_edit_text = None
        if isinstance(node, ImageCard) and node.latex:
            act_edit_formula = menu.addAction("Redigera formel...")
        if isinstance(node, ImageCard) and node.text_src is not None:
            act_edit_text = menu.addAction("Redigera text...")
        if isinstance(node, NoteCard) and any(k == "math" for k, _v, _d in split_math_text(node.text_item.toPlainText())):
            act_note_formulas = menu.addAction("Rita formlerna i lappen som bilder")
        arrange = self._add_arrange_menu(menu, node)

        chosen = menu.exec(global_pos)
        if chosen in arrange:
            mode, targets = arrange[chosen]
            self.arrange_items(targets, mode)
        elif act_edit_formula is not None and chosen == act_edit_formula:
            self.edit_formula_card(node)
        elif act_edit_text is not None and chosen == act_edit_text:
            self.edit_text_card(node)
        elif act_note_formulas is not None and chosen == act_note_formulas:
            self.note_formulas_to_cards(node)
        elif chosen in reduce_actions:
            targets = [it for it in self.scene().selectedItems() if isinstance(it, ImageCard)]
            if node not in targets:
                targets = [node]
            self.reduce_images(targets, reduce_actions[chosen])
        elif act_make_link is not None and chosen == act_make_link:
            node.begin_link_from_selection()
        elif chosen in link_actions:
            kind, tid, start = link_actions[chosen]
            if kind == "go":
                self.link_mgr.go_to(tid)
            elif kind == "remove":
                self.link_mgr.remove_link(node, tid, start)
            else:
                self.link_mgr.remove_incoming(node, tid)
        elif act_anim is not None and chosen == act_anim:
            node.set_anim_paused(not node.anim_paused)
        elif act_orig is not None and chosen == act_orig:
            node.set_display_scale(1.0)
            self.notify_board_changed()
        elif act_source is not None and chosen == act_source:
            self.source_cb(dict(node.source))
        elif chosen == act_copy:
            if not node.isSelected():
                node.setSelected(True)
            self.copy_selected()
        elif chosen == act_tags:
            label = "bild" if isinstance(node, ImageCard) else "textlapp"
            new_tags = ask_tags(
                self, f"Tagga {label}",
                "Taggar separerade med kommatecken:", list(node.tags)
            )
            if new_tags is not None:
                node.set_tags(new_tags)
                self.notify_board_changed()
        elif act_title and chosen == act_title:
            name, ok = QInputDialog.getText(
                self, "Namnge bild",
                "Titel eller beskrivning:",
                text=node.title
            )
            if ok:
                node.title = name.strip()
                node._update_tooltip()
                self.notify_board_changed()

    def recalculate_pair_offsets(self, item1, item2):
        shared_lines = [
            line for line in item1.lines
            if (line.item1 == item1 and line.item2 == item2) or (line.item1 == item2 and line.item2 == item1)
        ]
        count = len(shared_lines)
        if count == 0:
            return

        spacing = 55.0
        for index, line in enumerate(shared_lines):
            raw_offset = (index - (count - 1) / 2.0) * spacing
            direction = 1.0 if line.item1 == item1 else -1.0
            line.curve_offset = raw_offset * direction
            line.update_position()

    def create_connection(self, item1, item2):
        line = ConnectionLine(
            item1, item2,
            color=self.active_color,
            pen_style=self.active_pen_style,
            arrow_mode=self.active_arrow_mode
        )
        self.undo_stack.push(AddLineCommand(self, line))
        self.notify_board_changed()

    def cut_intersecting_lines(self, cut_segment: QLineF):
        cut_path = QPainterPath()
        cut_path.moveTo(cut_segment.p1())
        cut_path.lineTo(cut_segment.p2())

        items_hit = self.scene().items(cut_path)
        lines_to_remove = [item for item in items_hit if isinstance(item, ConnectionLine)]
        if lines_to_remove:
            self.undo_stack.push(RemoveItemsCommand(self, [], lines_to_remove))
            self.notify_board_changed()


class BoardTab(QWidget):
    boardChanged = pyqtSignal()
    sourceRequested = pyqtSignal(dict)

    def __init__(self, title: str = "Anslagstavla"):
        super().__init__()
        self.board_title = title
        self.scene = QGraphicsScene(-8000, -8000, 18000, 18000)
        self._notes: list[NoteCard] = []
        self._images: list[ImageCard] = []
        self._groups: list[GroupFrame] = []
        self._drawings: list[DrawItem] = []
        self._timelines: list[TimelineItem] = []
        self._item_by_id: dict[str, object] = {}
        self.uid = str(uuid.uuid4())

        self.view = CorkboardView(self.scene, on_change_cb=self.boardChanged.emit)
        self.view.source_cb = self.sourceRequested.emit
        self._swatches: dict[str, list] = {}
        self.init_ui()
        self.view.colorsChanged.connect(self.refresh_swatches)
        self.refresh_swatches()
        self.setup_shortcuts()

    def register_item(self, item):
        if isinstance(item, NoteCard):
            if item not in self._notes:
                self._notes.append(item)
            self._item_by_id[item.node_id] = item
        elif isinstance(item, ImageCard):
            if item not in self._images:
                self._images.append(item)
            self._item_by_id[item.node_id] = item
        elif isinstance(item, GroupFrame):
            if item not in self._groups:
                self._groups.append(item)
            self._item_by_id[item.group_id] = item
        elif isinstance(item, TimelineItem):
            if item not in self._timelines:
                self._timelines.append(item)
            for t in item.ticks:
                self._item_by_id[t.node_id] = t
        elif isinstance(item, DrawItem):
            if item not in self._drawings:
                self._drawings.append(item)

    def unregister_item(self, item):
        if isinstance(item, NoteCard):
            if item in self._notes:
                self._notes.remove(item)
            self._item_by_id.pop(item.node_id, None)
        elif isinstance(item, ImageCard):
            if item in self._images:
                self._images.remove(item)
            self._item_by_id.pop(item.node_id, None)
        elif isinstance(item, GroupFrame):
            if item in self._groups:
                self._groups.remove(item)
            self._item_by_id.pop(item.group_id, None)
        elif isinstance(item, TimelineItem):
            if item in self._timelines:
                self._timelines.remove(item)
            for t in item.ticks:
                self._item_by_id.pop(t.node_id, None)
        elif isinstance(item, DrawItem):
            if item in self._drawings:
                self._drawings.remove(item)

    def _rebuild_registry(self):
        self._drawings.clear()
        self._timelines.clear()
        self._notes.clear()
        self._images.clear()
        self._groups.clear()
        self._item_by_id.clear()
        for item in self.scene.items():
            self.register_item(item)

    def setup_shortcuts(self):
        undo_shortcut = QShortcut(QKeySequence("Ctrl+Z"), self)
        undo_shortcut.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        undo_shortcut.activated.connect(self.view.undo_stack.undo)

        redo_shortcut = QShortcut(QKeySequence("Ctrl+Shift+Z"), self)
        redo_shortcut.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        redo_shortcut.activated.connect(self.view.undo_stack.redo)

        for seq, mode in (("Alt+Up", "forward"), ("Alt+Down", "backward"),
                          ("Alt+Shift+Up", "front"), ("Alt+Shift+Down", "back")):
            sc = QShortcut(QKeySequence(seq), self)
            sc.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
            sc.activated.connect(lambda m=mode: self.view.arrange_selected(m))

    # ----- färgval: den aktiva färgen markeras med en ring -----
    def _register_swatch(self, group: str, btn: QPushButton, hex_code: str | None, radius: int):
        btn.setProperty("swatch_radius", radius)
        btn.setProperty("swatch_hex", hex_code or "")
        btn.setProperty("swatch_text", btn.text())
        self._swatches.setdefault(group, []).append(btn)
        self._style_swatch(btn, False)

    @staticmethod
    def _style_swatch(btn: QPushButton, active: bool, fill: str | None = None):
        hex_code = fill or btn.property("swatch_hex")
        r = btn.property("swatch_radius")
        if btn.property("swatch_hex") == "" and fill is None:      # "..."-knapp utan egen färg
            btn.setStyleSheet("")
            return
        if active:
            border = "3px solid #ffffff"
        else:
            border = "1px solid #485060"
        btn.setStyleSheet(
            f"QPushButton {{ background-color: {hex_code}; border: {border}; border-radius: {r}px; padding: 0px; }}"
            f"QPushButton:hover {{ border: 2px solid #ffffff; }}")

    def refresh_swatches(self):
        current = {
            "note": self.view.active_note_color.name(),
            "group": self.view.active_group_color.name(),
            "draw": self.view.draw_color.name(),
            "thread": self.view.active_color.name(),
        }
        for group, buttons in self._swatches.items():
            cur = current[group].lower()
            matched = False
            custom_btn = None
            for btn in buttons:
                hx = btn.property("swatch_hex")
                if hx == "":
                    custom_btn = btn
                    continue
                is_active = hx.lower() == cur
                matched = matched or is_active
                self._style_swatch(btn, is_active)
            if custom_btn is not None:
                if matched:
                    custom_btn.setStyleSheet("")                  # vanlig knapp
                    custom_btn.setText(custom_btn.property("swatch_text") or "")
                else:                                              # egen färg: knappen visar färgen och är markerad
                    custom_btn.setText("")
                    self._style_swatch(custom_btn, True, fill=current[group])

    def init_ui(self):
        layout = QVBoxLayout(self)
        layout.setContentsMargins(10, 10, 10, 6)
        layout.setSpacing(6)

        top_bar = QHBoxLayout()
        top_bar.setSpacing(6)

        self.btn_load_board = QPushButton("Ladda")
        self.btn_load_board.clicked.connect(self.load_board_file)
        top_bar.addWidget(self.btn_load_board)

        self.btn_export_board = QPushButton("Exportera")
        self.btn_export_board.clicked.connect(self.export_board_file)
        top_bar.addWidget(self.btn_export_board)

        _add_separator(top_bar)

        self.btn_add_note = QPushButton("+ Ny textlapp")
        self.btn_add_note.setProperty("accent", True)
        self.btn_add_note.clicked.connect(lambda: self.view.add_note_card(edit=True))
        top_bar.addWidget(self.btn_add_note)

        self.btn_add_frame = QPushButton("+ Ny ram")
        self.btn_add_frame.setToolTip("Skapa en namngiven ram eller grupp runt kort")
        self.btn_add_frame.clicked.connect(self.create_named_frame)
        top_bar.addWidget(self.btn_add_frame)

        self.btn_add_timeline = QPushButton("+ Tidslinje")
        self.btn_add_timeline.setToolTip("Ny tidslinje: välj antal ticks. Varje tick har en textruta (dubbelklicka) och en tråd-punkt (högerdra till en lapp).")
        self.btn_add_timeline.clicked.connect(lambda: self.view.new_timeline_dialog())
        top_bar.addWidget(self.btn_add_timeline)

        top_bar.addSpacing(4)
        top_bar.addWidget(QLabel("Lappfärg:"))
        note_colors = [
            ("Gul", "#e8c547"),
            ("Blå", "#6ba4ff"),
            ("Grön", "#5cc896"),
            ("Rosa", "#e5989b"),
            ("Skiffer", "#2c3545"),
        ]
        for name, hex_code in note_colors:
            btn = QPushButton()
            btn.setToolTip(f"Lappfärg: {name}")
            btn.setFixedSize(22, 22)
            self._register_swatch("note", btn, hex_code, 4)
            btn.clicked.connect(lambda checked, c=hex_code: self.view.set_note_color(c))
            top_bar.addWidget(btn)

        btn_custom_note = QPushButton("...")
        btn_custom_note.setToolTip("Valfri lappfärg")
        btn_custom_note.setFixedSize(28, 22)
        self._register_swatch("note", btn_custom_note, None, 4)
        btn_custom_note.clicked.connect(self.open_note_color_picker)
        top_bar.addWidget(btn_custom_note)

        top_bar.addSpacing(4)
        top_bar.addWidget(QLabel("Gruppfärg:"))
        for name, hex_code in GROUP_COLORS[:5]:
            gbtn = QPushButton()
            gbtn.setToolTip(f"Gruppfärg: {name} (ändrar markerade grupper och nya grupper)")
            gbtn.setFixedSize(22, 22)
            self._register_swatch("group", gbtn, hex_code, 11)
            gbtn.clicked.connect(lambda checked, c=hex_code: self.view.set_group_color(c))
            top_bar.addWidget(gbtn)
        btn_custom_group = QPushButton("...")
        btn_custom_group.setToolTip("Valfri gruppfärg")
        btn_custom_group.setFixedSize(28, 22)
        self._register_swatch("group", btn_custom_group, None, 11)
        btn_custom_group.clicked.connect(self.open_group_color_picker)
        top_bar.addWidget(btn_custom_group)

        top_bar.addStretch()

        self.btn_fit_view = QPushButton("Anpassa vy")
        self.btn_fit_view.setToolTip("Visa alla kort på tavlan")
        self.btn_fit_view.clicked.connect(self.view.fit_all_items)
        top_bar.addWidget(self.btn_fit_view)

        self.btn_reset_zoom = QPushButton("100 %")
        self.btn_reset_zoom.setToolTip("Återställ zoom till 100 %")
        self.btn_reset_zoom.clicked.connect(self.view.reset_zoom)
        top_bar.addWidget(self.btn_reset_zoom)

        _add_separator(top_bar)

        self.btn_undo = QPushButton("Ångra")
        self.btn_undo.clicked.connect(self.view.undo_stack.undo)
        top_bar.addWidget(self.btn_undo)

        self.btn_redo = QPushButton("Gör om")
        self.btn_redo.clicked.connect(self.view.undo_stack.redo)
        top_bar.addWidget(self.btn_redo)

        layout.addWidget(_scrolling_row(top_bar))

        thread_bar = QHBoxLayout()
        thread_bar.setSpacing(6)

        thread_bar.addWidget(QLabel("Tråd:"))
        preset_colors = [
            ("Röd", "#e05a47"),
            ("Blå", "#5b8def"),
            ("Grön", "#52b788"),
            ("Gul", "#e8c547"),
            ("Lila", "#9d79bc"),
            ("Ljusgrå", "#cbd2d9"),
        ]

        for name, hex_code in preset_colors:
            btn = QPushButton()
            btn.setToolTip(name)
            btn.setFixedSize(22, 22)
            self._register_swatch("thread", btn, hex_code, 11)
            btn.clicked.connect(lambda checked, c=hex_code: self.select_thread_color(c))
            thread_bar.addWidget(btn)

        self.btn_custom_color = QPushButton("Fler...")
        self.btn_custom_color.setToolTip("Valfri trådfärg")
        self.btn_custom_color.setMinimumHeight(22)
        self.btn_custom_color.clicked.connect(self.open_thread_color_picker)
        self._register_swatch("thread", self.btn_custom_color, None, 11)
        thread_bar.addWidget(self.btn_custom_color)

        _add_separator(thread_bar)

        thread_bar.addWidget(QLabel("Stil:"))
        self.style_combo = QComboBox()
        self.style_combo.addItem("Heldragen", Qt.PenStyle.SolidLine)
        self.style_combo.addItem("Streckad", Qt.PenStyle.DashLine)
        self.style_combo.addItem("Prickad", Qt.PenStyle.DotLine)
        self.style_combo.currentIndexChanged.connect(self.change_line_style)
        thread_bar.addWidget(self.style_combo)

        thread_bar.addWidget(QLabel("Pilar:"))
        self.arrow_combo = QComboBox()
        self.arrow_combo.addItem("Ingen pil", "none")
        self.arrow_combo.addItem("Enkelpil", "single")
        self.arrow_combo.addItem("Dubbelpil", "double")
        self.arrow_combo.currentIndexChanged.connect(self.change_arrow_mode)
        thread_bar.addWidget(self.arrow_combo)

        _add_separator(thread_bar)

        self.snap_toggle = QCheckBox("Snappa till rutnät")
        self.snap_toggle.setToolTip("Lås kort och ramar mot rutnätet när de flyttas eller justeras")
        self.snap_toggle.toggled.connect(self.view.set_snap_to_grid)
        thread_bar.addWidget(self.snap_toggle)

        self.btn_align = QPushButton("Justera")
        self.btn_align.setToolTip("Justera markerade kort/ramar mot varandra")
        align_menu = QMenu(self)
        align_menu.addAction("Justera vänsterkant", lambda: self.view.align_selected("left"))
        align_menu.addAction("Centrera horisontellt", lambda: self.view.align_selected("hcenter"))
        align_menu.addAction("Justera högerkant", lambda: self.view.align_selected("right"))
        align_menu.addSeparator()
        align_menu.addAction("Justera överkant", lambda: self.view.align_selected("top"))
        align_menu.addAction("Centrera vertikalt", lambda: self.view.align_selected("vcenter"))
        align_menu.addAction("Justera underkant", lambda: self.view.align_selected("bottom"))
        self.btn_align.setMenu(align_menu)
        thread_bar.addWidget(self.btn_align)

        thread_bar.addStretch()

        info = QLabel("Dra tom yta: Rektangelmarkering • Ctrl+C/V: Kopiera/klistra in • Skroll: Zooma • Högerklick+dra: Länka")
        info.setStyleSheet("color: #8a92a2; font-size: 11px;")
        thread_bar.addWidget(info)

        layout.addWidget(_scrolling_row(thread_bar))

        draw_bar = QHBoxLayout()
        draw_bar.setSpacing(6)
        draw_bar.addWidget(QLabel("Rita:"))
        self.tool_buttons: dict[str, QPushButton] = {}
        for key, label, tip in [
            ("select", "Markera", "Markera och flytta kort och ritningar"),
            ("pen", "Penna", "Frihandsteckning"),
            ("line", "Linje", "Rak linje (håll Skift för 45°-steg)"),
            ("arrow", "Pil", "Pil (håll Skift för 45°-steg)"),
            ("rect", "Rektangel", "Rektangel (håll Skift för kvadrat)"),
            ("ellipse", "Ellips", "Ellips (håll Skift för cirkel)"),
            ("erase", "Sudd", "Klicka eller dra över ritningar för att ta bort dem"),
        ]:
            tb = QPushButton(label)
            tb.setCheckable(True)
            tb.setToolTip(tip)
            tb.clicked.connect(lambda checked, k=key: self.select_tool(k))
            draw_bar.addWidget(tb)
            self.tool_buttons[key] = tb
        self.tool_buttons["select"].setChecked(True)
        self.view.tool_reset_cb = lambda: self.select_tool("select")

        _add_separator(draw_bar)
        draw_bar.addWidget(QLabel("Ritfärg:"))
        for hex_code in ("#f2f2f2", "#e05a47", "#e8c547", "#52b788", "#5b8def", "#9d79bc", "#15171a"):
            dbtn = QPushButton()
            dbtn.setFixedSize(22, 22)
            dbtn.setToolTip(hex_code)
            self._register_swatch("draw", dbtn, hex_code, 11)
            dbtn.clicked.connect(lambda checked, c=hex_code: self.view.set_draw_color(c))
            draw_bar.addWidget(dbtn)
        btn_draw_custom = QPushButton("...")
        btn_draw_custom.setFixedSize(28, 22)
        self._register_swatch("draw", btn_draw_custom, None, 11)
        btn_draw_custom.setToolTip("Valfri ritfärg")
        btn_draw_custom.clicked.connect(self.open_draw_color_picker)
        draw_bar.addWidget(btn_draw_custom)
        draw_bar.addWidget(QLabel("Tjocklek:"))
        self.width_combo = QComboBox()
        for wv in (1, 2, 3, 5, 8, 12, 20):
            self.width_combo.addItem(f"{wv} px", float(wv))
        self.width_combo.setCurrentIndex(2)
        self.width_combo.currentIndexChanged.connect(lambda i: self.view.set_draw_width(self.width_combo.itemData(i)))
        draw_bar.addWidget(self.width_combo)
        draw_bar.addStretch()
        hint2 = QLabel("Esc = tillbaka till Markera • ritningar kan markeras, flyttas, färgändras och ångras")
        hint2.setStyleSheet("color: #8a92a2; font-size: 11px;")
        draw_bar.addWidget(hint2)
        layout.addWidget(_scrolling_row(draw_bar))
        layout.addWidget(self.view)

    def create_named_frame(self):
        title, ok = QInputDialog.getText(self, "Ny grupp/ram", "Rubrik på ramen:", text="Grupp")
        if not ok:
            return
        title = title.strip() or "Grupp"

        selected_cards = [
            it for it in self.scene.selectedItems()
            if isinstance(it, (NoteCard, ImageCard, TimelineItem))
        ]
        if selected_cards:
            union = QRectF()
            for c in selected_cards:
                r = full_scene_rect(c)
                union = r if union.isNull() else union.united(r)
            padded = union.adjusted(-28, -42, 28, 28)
            self.view.add_group_frame(title=title, pos=padded.topLeft(), width=padded.width(), height=padded.height())
        else:
            self.view.add_group_frame(title=title)

    def get_card_count(self) -> int:
        return len(self._notes) + len(self._images)

    def get_all_tagged_items(self) -> list[dict]:
        results = []
        board_title = self.board_title
        for item in self._notes:
            if item.tags:
                results.append({
                    "node_id": item.node_id,
                    "kind": "note",
                    "tags": item.tags,
                    "text": item.text_item.toPlainText().strip(),
                    "board_title": board_title
                })
        for item in self._images:
            if item.tags:
                results.append({
                    "node_id": item.node_id,
                    "kind": "image",
                    "tags": item.tags,
                    "text": item.title or "Bild på anslagstavla",
                    "board_title": board_title
                })
        return results

    def get_all_tagged_notes(self) -> list[dict]:
        return self.get_all_tagged_items()

    def replace_tag(self, old: str, new: str | None = None) -> int:
        count = 0
        for item in list(self._notes) + list(self._images):
            if old in item.tags:
                item.set_tags(_replace_in_list(item.tags, old, new))
                count += 1
        if count:
            self.boardChanged.emit()
        return count

    def search_board(self, query: str) -> list[dict]:
        q = query.strip().lower()
        if not q:
            return []
        matches = []
        board_title = self.board_title
        for item in self._notes:
            text = item.text_item.toPlainText().strip()
            if q in text.lower() or any(q in t.lower() for t in item.tags):
                matches.append({
                    "node_id": item.node_id,
                    "kind": "note",
                    "title": f"{board_title} – Textlapp",
                    "snippet": text or "(Tom textlapp)",
                    "tags": item.tags
                })
        for item in self._images:
            title = item.title or "Bild på anslagstavla"
            if q in title.lower() or any(q in t.lower() for t in item.tags) or q == "bild":
                matches.append({
                    "node_id": item.node_id,
                    "kind": "image",
                    "title": f"{board_title} – Bild: {title}",
                    "snippet": ", ".join(f"#{t}" for t in item.tags) if item.tags else title,
                    "tags": item.tags
                })
        return matches

    def focus_node(self, node_id: str):
        target = self._item_by_id.get(node_id)
        if target is None:
            for item in self.scene.items():
                if _get_item_id(item) == node_id:
                    target = item
                    break
        if target is not None:
            self.scene.clearSelection()
            target.setSelected(True)
            self.view.centerOn(target)

    def select_thread_color(self, hex_code):
        self.view.set_thread_color(hex_code)

    def open_thread_color_picker(self):
        color = QColorDialog.getColor(self.view.active_color, self, "Välj trådfärg")
        if color.isValid():
            self.select_thread_color(color.name())

    def select_tool(self, tool: str):
        for key, btn in self.tool_buttons.items():
            btn.setChecked(key == tool)
        self.view.set_tool(tool)

    def open_group_color_picker(self):
        color = QColorDialog.getColor(self.view.active_group_color, self, "Välj gruppfärg")
        if color.isValid():
            self.view.set_group_color(color.name())

    def open_draw_color_picker(self):
        color = QColorDialog.getColor(self.view.draw_color, self, "Välj ritfärg")
        if color.isValid():
            self.view.set_draw_color(color.name())

    def open_note_color_picker(self):
        color = QColorDialog.getColor(self.view.active_note_color, self, "Välj färg på textlapp")
        if color.isValid():
            self.view.set_note_color(color.name())

    def change_line_style(self, index):
        self.view.set_thread_style(self.style_combo.itemData(index))

    def change_arrow_mode(self, index):
        self.view.set_arrow_mode(self.arrow_combo.itemData(index))

    def _pixmap_to_base64(self, pixmap: QPixmap) -> str:
        buffer = QBuffer()
        buffer.open(QIODevice.OpenModeFlag.WriteOnly)
        pixmap.save(buffer, "PNG")
        return base64.b64encode(buffer.data()).decode("ascii")

    def _base64_to_pixmap(self, b64_str: str) -> QPixmap:
        data = base64.b64decode(b64_str)
        pixmap = QPixmap()
        pixmap.loadFromData(data, "PNG")
        return pixmap

    def get_data(self):
        nodes_data = []
        groups_data = []
        lines_data = []
        seen_lines: set[int] = set()
        pen_style_map = {
            Qt.PenStyle.SolidLine: "solid",
            Qt.PenStyle.DashLine: "dash",
            Qt.PenStyle.DotLine: "dot"
        }

        for item in self._images:
            nodes_data.append({
                "id": item.node_id,
                "type": "image",
                "x": item.pos().x(),
                "y": item.pos().y(),
                "title": item.title,
                "tags": item.tags,
                "z": round(item.zValue(), 6),
                "scale": item.scale(),
                "latex": item.latex,
                "text_src": item.text_src,
                "latex_bg": item.latex_bg,
                "latex_fg": item.latex_fg,
                "latex_pt": item.latex_pt,
                "image_b64": _asset_or_b64(("bimg", item.content_id), ".png", item.png_bytes),
                **({"gif_b64": _asset_or_b64(("bgif", item.gif_id), ".gif", lambda it=item: it.gif_bytes)}
                   if item.gif_bytes else {})
            })
            for line in item.lines:
                if id(line) not in seen_lines:
                    seen_lines.add(id(line))
                    lines_data.append({
                        "from_id": _get_item_id(line.item1),
                        "to_id": _get_item_id(line.item2),
                        "color": line.color.name(),
                        "style": pen_style_map.get(line.pen_style, "solid"),
                        "arrow": line.arrow_mode
                    })

        for item in self._notes:
            nodes_data.append({
                "id": item.node_id,
                "type": "note",
                "x": item.pos().x(),
                "y": item.pos().y(),
                "text": item.text_item.toPlainText(),
                "color": item.bg_color.name(),
                "tags": item.tags,
                "z": round(item.zValue(), 6),
                "source": item.source,
                "w": item.width,
                "h": item.min_height,
                **({"links": [list(l) for l in item.get_links()]} if item._has_link else {}),
                **({"link_from": list(item.link_from)} if item.link_from else {})
            })
            for line in item.lines:
                if id(line) not in seen_lines:
                    seen_lines.add(id(line))
                    lines_data.append({
                        "from_id": _get_item_id(line.item1),
                        "to_id": _get_item_id(line.item2),
                        "color": line.color.name(),
                        "style": pen_style_map.get(line.pen_style, "solid"),
                        "arrow": line.arrow_mode
                    })

        for item in self._groups:
            groups_data.append({
                "id": item.group_id,
                "title": item.title,
                "x": item.pos().x(),
                "y": item.pos().y(),
                "width": item.width,
                "height": item.height,
                "z": round(item.zValue(), 6),
                "color": item.border_color.name()
            })
            for line in item.lines:
                if id(line) not in seen_lines:
                    seen_lines.add(id(line))
                    lines_data.append({
                        "from_id": _get_item_id(line.item1),
                        "to_id": _get_item_id(line.item2),
                        "color": line.color.name(),
                        "style": pen_style_map.get(line.pen_style, "solid"),
                        "arrow": line.arrow_mode
                    })

        timelines_data = []
        for item in self._timelines:
            timelines_data.append({
                "id": item.timeline_id,
                "x": item.pos().x(),
                "y": item.pos().y(),
                "width": item.width,
                "color": item.color.name(),
                "bg": item.bg,
                "fg": item.fg,
                **({"vertical": True} if item.vertical else {}),
                "z": round(item.zValue(), 6),
                "ticks": [{"id": t.node_id, "f": round(t.frac, 6), **({"label": t.label} if t.label else {})}
                          for t in item.ticks],
            })
            for line in item.lines:
                if id(line) not in seen_lines:
                    seen_lines.add(id(line))
                    lines_data.append({
                        "from_id": _get_item_id(line.item1),
                        "to_id": _get_item_id(line.item2),
                        "color": line.color.name(),
                        "style": pen_style_map.get(line.pen_style, "solid"),
                        "arrow": line.arrow_mode
                    })

        return {
            "title": self.board_title,
            "uid": self.uid,
            "nodes": nodes_data,
            "groups": groups_data,
            **({"timelines": timelines_data} if timelines_data else {}),
            "drawings": [dict(d.to_dict(), z=round(d.zValue(), 6)) for d in self._drawings],
            "lines": lines_data
        }

    def load_data(self, data):
        self.board_title = data.get("title", self.board_title)
        self.uid = data.get("uid") or self.uid
        self.view._draw_state = None
        self.view._erase_state = None
        self.scene.clear()
        self._drawings.clear()
        self._timelines.clear()
        self._notes.clear()
        self._images.clear()
        self._groups.clear()
        self._item_by_id.clear()
        self.view.undo_stack.clear()
        self.view.reset_zoom()

        style_map = {
            "solid": Qt.PenStyle.SolidLine,
            "dash": Qt.PenStyle.DashLine,
            "dot": Qt.PenStyle.DotLine
        }

        id_to_connectable: dict[str, object] = {}

        for g in data.get("groups", []):
            grp = GroupFrame(
                title=g.get("title", "Grupp"),
                width=g.get("width", 420.0),
                height=g.get("height", 300.0),
                border_color=g.get("color", "#5b8def"),
                group_id=g.get("id")
            )
            grp.setPos(g.get("x", 0.0), g.get("y", 0.0))
            _apply_saved_z(grp, g)
            self.scene.addItem(grp)
            self.register_item(grp)
            id_to_connectable[grp.group_id] = grp

        for t in data.get("timelines", []):
            try:
                fr = [(str(tk.get("id") or uuid.uuid4()), min(1.0, max(0.0, float(tk.get("f", 0.5))))) for tk in t.get("ticks", [])]
                tl = TimelineItem(width=float(t.get("width", 640.0)), color=t.get("color", "#e2e6ed"),
                                  fracs=[f for _i, f in fr] or None, timeline_id=t.get("id"),
                                  bg=t.get("bg", ""), fg=t.get("fg", ""), vertical=bool(t.get("vertical")))
                if fr:
                    for tick, (tid, _f), td in zip(tl.ticks, fr, t.get("ticks", [])):
                        tick.node_id = tid
                        tick.label = str(td.get("label") or "")
                tl.setPos(float(t.get("x", 0.0)), float(t.get("y", 0.0)))
            except (TypeError, ValueError):
                continue
            _apply_saved_z(tl, t)
            self.scene.addItem(tl)
            self.register_item(tl)
            for tick in tl.ticks:
                id_to_connectable[tick.node_id] = tick

        for n in data.get("nodes", []):
            if n.get("type") == "image":
                card = ImageCard(
                    None,
                    png=base64.b64decode(n["image_b64"]),
                    node_id=n["id"],
                    tags=n.get("tags", []),
                    title=n.get("title", ""),
                    scale=n.get("scale", 1.0)
                )
                card.latex = n.get("latex") or None
                card.text_src = n["text_src"] if isinstance(n.get("text_src"), str) else None
                card.latex_bg = normalize_math_bg(n.get("latex_bg"))
                card.latex_fg = normalize_math_fg(n.get("latex_fg"))
                card.latex_pt = float(n.get("latex_pt") or 18.0)
                if n.get("gif_b64"):
                    try:
                        card.set_gif(base64.b64decode(n["gif_b64"]))
                    except Exception:
                        pass
                card.setPos(n["x"], n["y"])
                _apply_saved_z(card, n)
                self.scene.addItem(card)
                self.register_item(card)
                id_to_connectable[card.node_id] = card
            elif n.get("type") == "note":
                note = NoteCard(
                    text=n.get("text", ""),
                    bg_color=n.get("color", "#e8c547"),
                    node_id=n["id"],
                    tags=n.get("tags", []),
                    source=n.get("source")
                )
                if n.get("w") or n.get("h"):
                    note.set_size(float(n.get("w") or note.width), float(n.get("h") or note.min_height))
                try:
                    if n.get("links"):
                        note.set_links([(int(a), int(b), str(c)) for a, b, c in n["links"]])
                    lf = n.get("link_from") or []
                    note.link_from = [str(lf)] if isinstance(lf, str) else [str(x) for x in lf]
                except (TypeError, ValueError):
                    pass
                note.setPos(n["x"], n["y"])
                _apply_saved_z(note, n)
                self.scene.addItem(note)
                self.register_item(note)
                id_to_connectable[note.node_id] = note

        for d in data.get("drawings", []):
            try:
                pts = [QPointF(float(x), float(y)) for x, y in d.get("points", [])]
                if not pts:
                    continue
                item = DrawItem(d.get("kind", "pen"), pts, d.get("color", "#f2f2f2"),
                                float(d.get("width", 3.0)), d.get("id"))
                item.setPos(float(d.get("x", 0.0)), float(d.get("y", 0.0)))
            except (TypeError, ValueError):
                continue
            _apply_saved_z(item, d)
            self.scene.addItem(item)
            self.register_item(item)

        affected_pairs = set()
        for l in data.get("lines", []):
            n1 = id_to_connectable.get(l.get("from_id"))
            n2 = id_to_connectable.get(l.get("to_id"))
            if n1 and n2:
                line = ConnectionLine(
                    n1, n2,
                    color=l.get("color", "#e05a47"),
                    pen_style=style_map.get(l.get("style", "solid"), Qt.PenStyle.SolidLine),
                    arrow_mode=l.get("arrow", "none")
                )
                self.scene.addItem(line)
                n1.lines.append(line)
                n2.lines.append(line)
                affected_pairs.add((n1, n2))

        for n1, n2 in affected_pairs:
            self.view.recalculate_pair_offsets(n1, n2)

        self.view.normalize_z()
        self.view.ensure_scene_bounds()
        self.boardChanged.emit()

    def export_board_file(self):
        file_path, _ = QFileDialog.getSaveFileName(
            self, "Exportera anslagstavla separat", "",
            "Anslagstavla (*.board.json);;JSON-fil (*.json)"
        )
        if not file_path:
            return
        try:
            payload = {
                "type": "board_only",
                "board": self.get_data()
            }
            with open(file_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=2)
        except Exception as e:
            QMessageBox.critical(self, "Fel vid export", f"Kunde inte exportera tavlan: {e}")

    def load_board_file(self):
        file_path, _ = QFileDialog.getOpenFileName(
            self, "Ladda anslagstavla", "",
            "Anslagstavla (*.board.json *.json);;Alla filer (*)"
        )
        if not file_path:
            return
        try:
            with open(file_path, "r", encoding="utf-8") as f:
                payload = json.load(f)
            board_data = payload["board"] if "board" in payload else payload
            self.load_data(board_data)
        except Exception as e:
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte ladda tavlan: {e}")


# =====================================================================
# PDF-FLIK (KONTINUERLIG SKROLLNING)
# =====================================================================

def _words_text(words, indices) -> str:
    parts = []
    prev = None
    for i in indices:
        w = words[i]
        if prev is not None:
            parts.append("\n" if w[5] != prev[5] else " ")
        parts.append(w[4])
        prev = w
    return "".join(parts)


def _merge_word_rects(words, indices, y_offset: float = 0.0) -> list[list[float]]:
    rects: list[list[float]] = []
    prev_key = None
    for i in indices:
        w = words[i]
        key = (w[5], w[6])
        if key == prev_key and rects:
            r = rects[-1]
            r[0] = min(r[0], w[0])
            r[1] = min(r[1], w[1] + y_offset)
            r[2] = max(r[2], w[2])
            r[3] = max(r[3], w[3] + y_offset)
        else:
            rects.append([w[0], w[1] + y_offset, w[2], w[3] + y_offset])
            prev_key = key
    return rects


def _index_runs(indices) -> list[list[int]]:
    runs: list[list[int]] = []
    for i in sorted(indices):
        if runs and i == runs[-1][-1] + 1:
            runs[-1].append(i)
        else:
            runs.append([i])
    return runs


def _line_context(words, indices, limit: int = 260) -> str:
    keys = {(words[i][5], words[i][6]) for i in indices}
    text = " ".join(w[4] for w in words if (w[5], w[6]) in keys)
    if len(text) > limit:
        text = text[:limit].rstrip() + "…"
    return text


class PdfPageView(QGraphicsView):
    MIN_ZOOM = 0.2
    MAX_ZOOM = 6.0
    PAGE_MARGIN = 30.0
    PAGE_GAP = 28.0

    zoomChanged = pyqtSignal(float)
    pageStepRequested = pyqtSignal(int)
    activePageChanged = pyqtSignal(int)
    selectionChanged = pyqtSignal()
    tagsClicked = pyqtSignal(list, QPoint)
    contextRequested = pyqtSignal(int, QPointF, QPoint)
    shown = pyqtSignal()
    resized = pyqtSignal()

    def __init__(self):
        scene = QGraphicsScene()
        super().__init__(scene)
        self._scene = scene
        self.setRenderHint(QPainter.RenderHint.Antialiasing)
        self.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.AnchorViewCenter)
        self.setResizeAnchor(QGraphicsView.ViewportAnchor.AnchorViewCenter)
        self.setBackgroundBrush(QBrush(QColor("#14171c")))
        self.setStyleSheet("background-color: #14171c; border: 1px solid #2b303a; border-radius: 4px;")
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        self.viewport().setMouseTracking(True)

        self._zoom = 1.0
        self._pages: list[dict] = []
        self._has_document_content = False

        # Lat rendering: sidor ritas bara när de är nära synfältet.
        self._bounds: list[float] = []
        self._max_w = 0.0
        self._words_cb = None
        self._render_cb = None
        self._rendered: set[int] = set()
        self._pending_scroll: int | None = None
        self._lod_timer = QTimer(self)
        self._lod_timer.setSingleShot(True)
        self._lod_timer.timeout.connect(self._update_lod)

        self._tag_items: list = []
        self._tag_hits: list = []
        self._sel_items: list = []
        self._search_items: list = []
        self._tts_items: list = []

        self._sel = None
        self._anchor = None
        self._press_view_pos = None
        self._right_press_pos = None
        self._dragging = False
        self._panning = False
        self._last_pan_pos = None

        self.verticalScrollBar().valueChanged.connect(self._update_visible_page)
        self.verticalScrollBar().valueChanged.connect(lambda _v: self.request_lod())

    @property
    def zoom(self) -> float:
        return self._zoom

    def max_page_width(self) -> float:
        return self._max_w

    def request_lod(self, delay: int = 20, restart: bool = False):
        if restart or not self._lod_timer.isActive():
            self._lod_timer.start(delay)

    def showEvent(self, event):
        super().showEvent(event)
        QTimer.singleShot(0, self._on_shown)

    def _on_shown(self):
        if self._pending_scroll is not None:
            page = self._pending_scroll
            self._pending_scroll = None
            self.scroll_to_page(page)
        self.shown.emit()
        self.request_lod(0, True)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.request_lod(60, True)
        self.resized.emit()

    def page_words(self, page_idx: int) -> list:
        if self._words_cb is None or not (0 <= page_idx < len(self._pages)):
            return []
        return self._words_cb(page_idx)

    def has_page(self) -> bool:
        return self._has_document_content and bool(self._pages)

    def _reset_scene(self):
        self._lod_timer.stop()
        self._scene.clear()
        self._pages = []
        self._bounds = []
        self._max_w = 0.0
        self._rendered = set()
        self._pending_scroll = None
        self._words_cb = None
        self._render_cb = None
        self._has_document_content = False
        self._tag_items = []
        self._tag_hits = []
        self._sel_items = []
        self._search_items = []
        self._tts_items = []
        self._sel = None
        self._anchor = None
        self._press_view_pos = None
        self._right_press_pos = None
        self._dragging = False

    def show_message(self, text: str):
        self._reset_scene()
        item = QGraphicsSimpleTextItem(text)
        item.setBrush(QBrush(QColor("#8a92a2")))
        item.setFont(QFont("Segoe UI", 12))
        self._scene.addItem(item)
        br = item.boundingRect()
        self._scene.setSceneRect(QRectF(0, 0, br.width(), br.height()).adjusted(-60, -60, 60, 60))
        self.viewport().setCursor(Qt.CursorShape.ArrowCursor)
        self.selectionChanged.emit()

    def set_continuous_pages(self, page_specs: list[dict], words_cb=None, render_cb=None):
        """Bygger bara sidornas vita platshållare. Själva sidbilderna ritas lazy i _update_lod."""
        self._reset_scene()
        if not page_specs:
            return
        self._words_cb = words_cb
        self._render_cb = render_cb

        max_w = max(ps["width"] for ps in page_specs)
        y_cursor = 0.0
        pen = QPen(QColor("#2b303a"), 1.0)
        pen.setCosmetic(True)
        white = QBrush(QColor("#ffffff"))

        for ps in page_specs:
            pw = ps["width"]
            ph = ps["height"]
            x_left = (max_w - pw) / 2.0
            y_top = y_cursor

            border = QGraphicsRectItem(QRectF(x_left - 1, y_top - 1, pw + 2, ph + 2))
            border.setPen(pen)
            border.setBrush(white)
            border.setZValue(-1)
            border.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
            self._scene.addItem(border)

            self._pages.append({
                "index": ps["index"],
                "x_left": x_left,
                "y_top": y_top,
                "width": pw,
                "height": ph,
                "pixmap_item": None,
                "scale": 1.0,
                "target": 0.0,
            })
            self._bounds.append(y_top + ph + self.PAGE_GAP / 2.0)
            y_cursor += ph + self.PAGE_GAP

        self._max_w = max_w
        total_h = max(0.0, y_cursor - self.PAGE_GAP)
        m = self.PAGE_MARGIN
        self._scene.setSceneRect(QRectF(-m, -m, max_w + 2 * m, total_h + 2 * m))
        self._has_document_content = True
        self.selectionChanged.emit()
        self.request_lod(0, True)

    def _drop_page_pixmap(self, page_idx: int):
        p = self._pages[page_idx]
        item = p["pixmap_item"]
        if item is not None:
            if item.scene() is not None:
                self._scene.removeItem(item)
            p["pixmap_item"] = None
            p["target"] = 0.0
        self._rendered.discard(page_idx)

    def _update_lod(self):
        """Ritar sidor nära synfältet, släpper bilder långt bort."""
        if not self._pages or self._render_cb is None or not self.isVisible():
            return
        wanted = self._zoom * (self.devicePixelRatioF() or 1.0)
        top = self.mapToScene(0, 0).y()
        bottom = self.mapToScene(0, self.viewport().height()).y()
        first = self.page_at_scene_y(top)
        last = self.page_at_scene_y(bottom)
        n = len(self._pages)
        lo, hi = max(0, first - 1), min(n - 1, last + 1)

        for idx in [i for i in self._rendered if i < first - 2 or i > last + 2]:
            self._drop_page_pixmap(idx)

        centre = (first + last) / 2.0
        todo = []
        for i in range(lo, hi + 1):
            p = self._pages[i]
            if p["pixmap_item"] is None or abs(p["target"] / wanted - 1.0) > 0.01:
                todo.append(i)
        todo.sort(key=lambda i: (not (first <= i <= last), abs(i - centre)))

        t0 = time.perf_counter()
        for k, i in enumerate(todo):
            in_view = first <= i <= last
            if not in_view and k > 0 and (time.perf_counter() - t0) > 0.03:
                self.request_lod(0, True)  # fortsätt med grannsidor i nästa varv
                break
            p = self._pages[i]
            try:
                pixmap, eff = self._render_cb(i, wanted)
            except Exception:
                p["target"] = wanted
                continue
            item = p["pixmap_item"]
            if item is None:
                item = QGraphicsPixmapItem()
                item.setTransformationMode(Qt.TransformationMode.SmoothTransformation)
                item.setPos(p["x_left"], p["y_top"])
                item.setZValue(0)
                item.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
                self._scene.addItem(item)
                p["pixmap_item"] = item
            item.setPixmap(pixmap)
            item.setScale(1.0 / eff)
            p["scale"] = eff
            p["target"] = wanted
            self._rendered.add(i)

    def page_at_scene_y(self, sy: float) -> int:
        if not self._pages:
            return 0
        return min(bisect_left(self._bounds, sy), len(self._pages) - 1)

    def _update_visible_page(self):
        if not self._pages:
            return
        center_scene = self.mapToScene(self.viewport().rect().center())
        idx = self.page_at_scene_y(center_scene.y())
        self.activePageChanged.emit(idx)

    def scroll_to_page(self, page_idx: int):
        if 0 <= page_idx < len(self._pages):
            if not self.isVisible():
                self._pending_scroll = page_idx
                self.activePageChanged.emit(page_idx)
                return
            p = self._pages[page_idx]
            target_pt = QPointF(p["x_left"] + p["width"] / 2.0, p["y_top"] + 12.0)
            vbar = self.verticalScrollBar()
            view_pt = self.mapFromScene(target_pt)
            dy = view_pt.y() - 24
            vbar.setValue(vbar.value() + dy)
            self.activePageChanged.emit(page_idx)

    def _rect_item(self, r, fill: QColor, z: float, border: QColor | None = None) -> QGraphicsRectItem:
        item = QGraphicsRectItem(QRectF(r[0], r[1], r[2] - r[0], r[3] - r[1]))
        item.setBrush(QBrush(fill))
        if border is not None:
            pen = QPen(border, 1.0)
            pen.setCosmetic(True)
            item.setPen(pen)
        else:
            item.setPen(QPen(Qt.PenStyle.NoPen))
        item.setZValue(z)
        item.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self._scene.addItem(item)
        return item

    def _remove_items(self, items: list):
        for it in items:
            if it.scene() is not None:
                self._scene.removeItem(it)

    def set_tag_highlights(self, all_segments_by_page: dict[int, list[dict]]):
        self._remove_items(self._tag_items)
        self._tag_items = []
        self._tag_hits = []
        if not self.has_page():
            return

        for page_idx, segs in all_segments_by_page.items():
            if not (0 <= page_idx < len(self._pages)):
                continue
            p_info = self._pages[page_idx]
            ox, oy = p_info["x_left"], p_info["y_top"]
            for seg in segs:
                if not seg.get("tags"):
                    continue
                color = get_tag_color(seg["tags"][0])
                fill = QColor(color)
                fill.setAlpha(80)
                line = QColor(color)
                line.setAlpha(230)
                for r in seg["rects"]:
                    sr = [r[0] + ox, r[1] + oy, r[2] + ox, r[3] + oy]
                    self._tag_items.append(self._rect_item(sr, fill, 1.0))
                    self._tag_items.append(self._rect_item([sr[0], sr[3] - 1.2, sr[2], sr[3]], line, 1.1))
                    self._tag_hits.append((
                        QRectF(sr[0] - 1, sr[1] - 1, sr[2] - sr[0] + 2, sr[3] - sr[1] + 2),
                        seg
                    ))

    def set_search_highlight(self, page_idx: int, rects: list):
        self.clear_search_highlight()
        if not self.has_page() or not (0 <= page_idx < len(self._pages)):
            return
        p_info = self._pages[page_idx]
        ox, oy = p_info["x_left"], p_info["y_top"]
        fill = QColor(255, 170, 40, 110)
        border = QColor(255, 170, 40)
        for r in rects:
            sr = [r[0] + ox, r[1] + oy, r[2] + ox, r[3] + oy]
            self._search_items.append(self._rect_item(sr, fill, 1.5, border))

    def clear_search_highlight(self):
        if self._search_items:
            self._remove_items(self._search_items)
            self._search_items = []

    def set_tts_highlight(self, page_idx: int, rects: list, follow: bool = True):
        """Markerar ordet som läses upp (egen markering, rör inte sökträffar eller taggar)."""
        self.clear_tts_highlight()
        if not self.has_page() or not (0 <= page_idx < len(self._pages)) or not rects:
            return
        p_info = self._pages[page_idx]
        ox, oy = p_info["x_left"], p_info["y_top"]
        fill = QColor(80, 160, 255, 110)
        border = QColor(80, 160, 255)
        union = None
        for r in rects:
            sr = [r[0] + ox, r[1] + oy, r[2] + ox, r[3] + oy]
            self._tts_items.append(self._rect_item(sr, fill, 1.6, border))
            rr = QRectF(sr[0], sr[1], sr[2] - sr[0], sr[3] - sr[1])
            union = rr if union is None else union.united(rr)
        if follow and union is not None:
            self.ensureVisible(union, 60, 140)

    def clear_tts_highlight(self):
        if self._tts_items:
            self._remove_items(self._tts_items)
            self._tts_items = []

    def selection_range(self):
        return self._sel

    def has_selection(self) -> bool:
        return self._sel is not None

    def selected_text(self) -> str:
        if self._sel is None:
            return ""
        page_idx, i0, i1 = self._sel
        if not (0 <= page_idx < len(self._pages)):
            return ""
        words = self.page_words(page_idx)
        return _words_text(words, range(i0, i1 + 1))

    def clear_selection(self):
        if self._sel is not None:
            self._sel = None
            self._draw_selection()
            self.selectionChanged.emit()

    def _set_selection(self, page_idx: int, i0: int, i1: int):
        new_sel = (page_idx, min(i0, i1), max(i0, i1))
        if self._sel == new_sel:
            return
        self._sel = new_sel
        self._draw_selection()
        self.selectionChanged.emit()

    def _draw_selection(self):
        self._remove_items(self._sel_items)
        self._sel_items = []
        if self._sel is None:
            return
        page_idx, i0, i1 = self._sel
        if not (0 <= page_idx < len(self._pages)):
            return
        p_info = self._pages[page_idx]
        fill = QColor(ACCENT_COLOR)
        fill.setAlpha(95)
        for r in _merge_word_rects(self.page_words(page_idx), range(i0, i1 + 1), y_offset=p_info["y_top"]):
            sr = [r[0] + p_info["x_left"], r[1], r[2] + p_info["x_left"], r[3]]
            self._sel_items.append(self._rect_item(sr, fill, 2.0))

    def word_at_scene(self, p: QPointF, max_dist: float | None = None):
        if not self._pages:
            return None
        target_page = self.page_at_scene_y(p.y())
        candidate_pages = [target_page]
        reach = max(max_dist or 0.0, 14.0) + self.PAGE_GAP
        for neighbor in (target_page - 1, target_page + 1):
            if 0 <= neighbor < len(self._pages):
                n_info = self._pages[neighbor]
                if n_info["y_top"] - reach <= p.y() <= n_info["y_top"] + n_info["height"] + reach:
                    candidate_pages.append(neighbor)

        best = None
        best_d = None
        for p_idx in candidate_pages:
            p_info = self._pages[p_idx]
            px = p.x() - p_info["x_left"]
            py = p.y() - p_info["y_top"]
            for i, w in enumerate(self.page_words(p_idx)):
                dx = max(w[0] - px, 0.0, px - w[2])
                dy = max(w[1] - py, 0.0, py - w[3])
                d = dx * dx + dy * dy
                if d == 0.0:
                    return (p_idx, i)
                if best_d is None or d < best_d:
                    best, best_d = (p_idx, i), d
        if best is None:
            return None
        if max_dist is not None and best_d > max_dist * max_dist:
            return None
        return best

    def segments_at(self, p: QPointF) -> list[dict]:
        found: list[dict] = []
        for rect, seg in self._tag_hits:
            if rect.contains(p) and not any(seg is s for s in found):
                found.append(seg)
        return found

    def tags_at(self, p: QPointF) -> list[str]:
        tags: list[str] = []
        for seg in self.segments_at(p):
            for t in seg["tags"]:
                if t not in tags:
                    tags.append(t)
        return tags

    def zoom_to(self, new_zoom: float, use_mouse: bool = False):
        new_zoom = max(self.MIN_ZOOM, min(self.MAX_ZOOM, new_zoom))
        if abs(new_zoom - self._zoom) < 1e-6:
            return
        factor = new_zoom / self._zoom
        old_anchor = self.transformationAnchor()
        self.setTransformationAnchor(
            QGraphicsView.ViewportAnchor.AnchorUnderMouse if use_mouse
            else QGraphicsView.ViewportAnchor.AnchorViewCenter
        )
        self.scale(factor, factor)
        self.setTransformationAnchor(old_anchor)
        self._zoom = new_zoom
        self.request_lod(140, True)
        self.zoomChanged.emit(self._zoom)

    def wheelEvent(self, event):
        modifiers = event.modifiers()
        delta_y = event.angleDelta().y()
        delta_x = event.angleDelta().x()
        delta = delta_y if delta_y != 0 else delta_x

        if delta == 0:
            super().wheelEvent(event)
            return

        if modifiers & Qt.KeyboardModifier.ControlModifier:
            vbar = self.verticalScrollBar()
            step = int(-delta / 120 * max(40, vbar.singleStep() * 3))
            vbar.setValue(vbar.value() + step)
            event.accept()
            return

        if modifiers & Qt.KeyboardModifier.ShiftModifier:
            hbar = self.horizontalScrollBar()
            step = int(-delta / 120 * max(40, hbar.singleStep() * 3))
            hbar.setValue(hbar.value() + step)
            event.accept()
            return

        factor = 1.16 if delta > 0 else 1.0 / 1.16
        self.zoom_to(self._zoom * factor, use_mouse=True)
        event.accept()

    def keyPressEvent(self, event):
        if event.matches(QKeySequence.StandardKey.Copy):
            text = self.selected_text()
            if text:
                QApplication.clipboard().setText(text)
            event.accept()
            return
        key = event.key()
        if key == Qt.Key.Key_PageDown:
            self.pageStepRequested.emit(1)
            event.accept()
            return
        if key == Qt.Key.Key_PageUp:
            self.pageStepRequested.emit(-1)
            event.accept()
            return
        if key == Qt.Key.Key_Escape:
            self.clear_selection()
            self.clear_search_highlight()
            event.accept()
            return
        super().keyPressEvent(event)

    def contextMenuEvent(self, event):
        event.accept()

    def mousePressEvent(self, event):
        view_pos = event.position().toPoint()
        scene_pos = self.mapToScene(view_pos)
        btn = event.button()

        if btn == Qt.MouseButton.MiddleButton:
            self._panning = True
            self._last_pan_pos = view_pos
            self.viewport().setCursor(Qt.CursorShape.ClosedHandCursor)
            event.accept()
            return

        if btn == Qt.MouseButton.LeftButton and self.has_page():
            self.setFocus()
            self.clear_search_highlight()
            self._press_view_pos = view_pos
            self._dragging = False
            self._anchor = self.word_at_scene(scene_pos, 14.0)
            event.accept()
            return

        if btn == Qt.MouseButton.RightButton:
            self._right_press_pos = view_pos
            event.accept()
            return

        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        view_pos = event.position().toPoint()
        scene_pos = self.mapToScene(view_pos)

        if self._panning and self._last_pan_pos is not None:
            delta = view_pos - self._last_pan_pos
            self._last_pan_pos = view_pos
            self.horizontalScrollBar().setValue(self.horizontalScrollBar().value() - delta.x())
            self.verticalScrollBar().setValue(self.verticalScrollBar().value() - delta.y())
            event.accept()
            return

        if (event.buttons() & Qt.MouseButton.LeftButton) and self._press_view_pos is not None:
            if not self._dragging and (view_pos - self._press_view_pos).manhattanLength() >= 4:
                self._dragging = True
                if self._anchor is None:
                    self._anchor = self.word_at_scene(self.mapToScene(self._press_view_pos))
            if self._dragging and self._anchor is not None:
                cur = self.word_at_scene(scene_pos)
                if cur is not None and cur[0] == self._anchor[0]:
                    self._set_selection(self._anchor[0], self._anchor[1], cur[1])
            event.accept()
            return

        if self.has_page() and not event.buttons():
            tags = self.tags_at(scene_pos)
            if tags:
                cursor = Qt.CursorShape.PointingHandCursor
                tip = "Taggar: " + ", ".join(f"#{t}" for t in tags)
            elif self.word_at_scene(scene_pos, 1.0) is not None:
                cursor = Qt.CursorShape.IBeamCursor
                tip = ""
            else:
                cursor = Qt.CursorShape.ArrowCursor
                tip = ""
            self.viewport().setCursor(cursor)
            if tip != self.viewport().toolTip():
                self.viewport().setToolTip(tip)

        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        view_pos = event.position().toPoint()
        scene_pos = self.mapToScene(view_pos)
        btn = event.button()

        if self._panning and btn == Qt.MouseButton.MiddleButton:
            self._panning = False
            self._last_pan_pos = None
            self.viewport().setCursor(Qt.CursorShape.ArrowCursor)
            event.accept()
            return

        if btn == Qt.MouseButton.LeftButton and self._press_view_pos is not None:
            was_drag = self._dragging
            self._press_view_pos = None
            self._dragging = False
            self._anchor = None
            if not was_drag:
                tags = self.tags_at(scene_pos)
                self.clear_selection()
                if tags:
                    self.tagsClicked.emit(tags, event.globalPosition().toPoint())
            event.accept()
            return

        if btn == Qt.MouseButton.RightButton and self._right_press_pos is not None:
            moved = (view_pos - self._right_press_pos).manhattanLength() >= 5
            self._right_press_pos = None
            if not moved and self.has_page():
                p_idx = self.page_at_scene_y(scene_pos.y())
                p_info = self._pages[p_idx]
                local_pos = QPointF(scene_pos.x() - p_info["x_left"], scene_pos.y() - p_info["y_top"])
                self.contextRequested.emit(p_idx, local_pos, event.globalPosition().toPoint())
            event.accept()
            return

        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.has_page():
            hit = self.word_at_scene(self.mapToScene(event.position().toPoint()), 4.0)
            if hit is not None:
                self._set_selection(hit[0], hit[1], hit[1])
                event.accept()
                return
        super().mouseDoubleClickEvent(event)


EPUB_PAGE = (450.0, 640.0)      # sidstorlek (punkter) som e-boken sätts i när den öppnas
EPUB_FONT = 12.0                # grundstorlek; bokens egen CSS styr resten (em/%-storlekar följer denna)


class EpubError(Exception):
    pass


def epub_is_drm_protected(data: bytes) -> bool:
    """True om e-boken är kopieringsskyddad (annat än vanlig typsnittsförvrängning, som är harmlös)."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as zf:
            names = set(zf.namelist())
            if "META-INF/rights.xml" in names:
                return True
            if "META-INF/encryption.xml" in names:
                xml = zf.read("META-INF/encryption.xml").decode("utf-8", "ignore")
                algos = re.findall(r'Algorithm="([^"]+)"', xml)
                harmless = ("idpf.org/2008/embedding", "ns.adobe.com/pdf/enc#RC")
                return any(not any(h in a for h in harmless) for a in algos)
    except Exception:
        return False
    return False


def epub_to_pdf_bytes(data: bytes) -> tuple[bytes, str]:
    """Sätter en EPUB i sidor med MuPDF, som följer bokens egen CSS (typsnitt, marginaler, justering, rubriker, bilder),
    och ger en vanlig PDF (så att taggning, sök, uppläsning m.m. fungerar) samt bokens titel."""
    if fitz is None:
        raise EpubError("PyMuPDF saknas.")
    if epub_is_drm_protected(data):
        raise EpubError("Boken är kopieringsskyddad (DRM) och går inte att öppna.")
    try:
        src = fitz.open(stream=data, filetype="epub")
        src.layout(width=EPUB_PAGE[0], height=EPUB_PAGE[1], fontsize=EPUB_FONT)
        if src.page_count == 0:
            raise EpubError("Boken innehåller inga sidor.")
        toc = src.get_toc()
        title = (src.metadata or {}).get("title") or ""
        pdf = fitz.open("pdf", src.convert_to_pdf())
    except EpubError:
        raise
    except Exception as e:
        raise EpubError(f"Kunde inte läsa e-boken: {e}")
    try:
        if toc:
            pdf.set_toc(toc)
        if title:
            pdf.set_metadata({"title": title})
        out = pdf.tobytes(garbage=3, deflate=True)
    finally:
        pdf.close()
        src.close()
    return out, title


_TTS_RATES = [("0,6×", -0.6), ("0,8×", -0.3), ("1×", 0.0), ("1,25×", 0.25), ("1,5×", 0.5), ("2×", 0.85)]
_TTS_NO_MERGE = {"och", "eller", "samt", "resp", "el", "att", "and", "or"}


# ======================= Piper (offline, neurala röster) =======================
PIPER_RELEASE = "2023.11.14-2"
PIPER_VOICES_URL = "https://huggingface.co/rhasspy/piper-voices/resolve/main"
# (visningsnamn, språkkod, sökväg i rösterna, ungefärlig storlek i MB)
PIPER_CATALOG = [
    ("Svenska – NST (medium)", "sv_SE", "sv/sv_SE/nst/medium/sv_SE-nst-medium", 63),
    ("Engelska – Ryan (medium)", "en_US", "en/en_US/ryan/medium/en_US-ryan-medium", 63),
    ("Engelska – Ryan (high, större och mer detaljerad)", "en_US", "en/en_US/ryan/high/en_US-ryan-high", 114),
]


def piper_dir() -> str:
    """Mappen där Piper och rösterna ligger (CWP_PIPER_DIR kan peka om den, t.ex. i tester)."""
    return os.environ.get("CWP_PIPER_DIR") or os.path.join(os.path.expanduser("~"), ".completewriterpro", "piper")


def piper_exe() -> str | None:
    """Sökväg till piper-programmet, eller None om det inte är installerat."""
    d = piper_dir()
    names = ["piper.exe", "piper"] if os.name == "nt" else ["piper"]
    for sub in ("piper", ""):
        for n in names:
            f = os.path.join(d, sub, n) if sub else os.path.join(d, n)
            if os.path.isfile(f):
                return f
    return None


def piper_voice_files() -> list[tuple[str, str]]:
    """[(röstnamn, sökväg till .onnx)] för alla röster i voices-mappen som har sin .json bredvid."""
    vd = os.path.join(piper_dir(), "voices")
    out = []
    try:
        for f in sorted(os.listdir(vd)):
            if f.endswith(".onnx") and os.path.isfile(os.path.join(vd, f + ".json")):
                out.append((f[:-5], os.path.join(vd, f)))
    except OSError:
        pass
    return out


def piper_available() -> bool:
    return piper_exe() is not None and bool(piper_voice_files())


def piper_speed(rate: float) -> float:
    """Qt-hastighet (-1..1) → talhastighet (0,6× … 2×) enligt samma skala som menyn."""
    return 2.0 ** (max(-1.0, min(1.0, rate)) * 1.2)


def piper_word_offsets(words: list[str]) -> list[float]:
    """Uppskattad starttid (0..1 av hela biten) för varje ord. Långa ord tar längre tid, och skiljetecken ger paus."""
    w = []
    for t in words:
        x = 2.0 + len([c for c in t if c.isalnum()]) * 1.0
        if t[-1:] in ",;:":
            x += 4.0
        elif t[-1:] in ".!?":
            x += 9.0
        w.append(x)
    tot = sum(w) or 1.0
    out, acc = [], 0.0
    for x in w:
        out.append(acc / tot)
        acc += x
    return out


class TtsState(Enum):
    Ready = 0
    Speaking = 1
    Paused = 2
    Error = 3


def _tts_is(state, name: str) -> bool:
    return getattr(state, "name", None) == name


class PiperVoice:
    def __init__(self, name: str, path: str):
        self._name = name
        self.path = path
        self.lang = name.split("-")[0]           # t.ex. sv_SE

    def name(self) -> str:
        return self._name


class QtWavPlayer(QObject):
    """Spelar en WAV-fil via QtMultimedia. Samma gränssnitt används av testernas låtsasspelare."""
    position = pyqtSignal(int)       # ms
    finished = pyqtSignal()
    failed = pyqtSignal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        from PyQt6.QtMultimedia import QMediaPlayer, QAudioOutput
        self._M = QMediaPlayer
        self._out = QAudioOutput(self)
        self._pl = QMediaPlayer(self)
        self._pl.setAudioOutput(self._out)
        self._pl.positionChanged.connect(self.position.emit)
        self._pl.mediaStatusChanged.connect(self._status)
        self._pl.errorOccurred.connect(lambda _e, msg="": self.failed.emit(self._pl.errorString() or "uppspelningsfel"))
        self._stopped = False

    def _status(self, st):
        if st == self._M.MediaStatus.EndOfMedia and not self._stopped:
            self.finished.emit()

    def play(self, path: str):
        self._stopped = False
        self._pl.setSource(QUrl.fromLocalFile(path))
        self._pl.play()

    def duration(self) -> int:
        return int(self._pl.duration())

    def pause(self):
        self._pl.pause()

    def resume(self):
        self._pl.play()

    def stop(self):
        self._stopped = True
        self._pl.stop()
        self._pl.setSource(QUrl())


class PiperEngine(QObject):
    """Har samma gränssnitt som QTextToSpeech (det PdfTab använder) men syntetiserar med Piper-programmet:
    texten skickas till piper som skriver en WAV-fil, som sedan spelas upp. Piper ger inga ordtider, så ordet som
    markeras uppskattas från uppspelningstiden och ordens längd. Nästa bit förberäknas medan den förra spelas."""
    sayingWord = pyqtSignal(str, int, int, int)
    stateChanged = pyqtSignal(object)
    errorOccurred = pyqtSignal(object, str)
    _synthDone = pyqtSignal(str, str, str, int)  # text, wav-sökväg, felmeddelande, generation

    PLAYER_FACTORY = None                        # tester sätter en låtsasspelare

    def __init__(self, parent=None):
        super().__init__(parent)
        self._voices = [PiperVoice(n, f) for n, f in piper_voice_files()]
        self._locale = QLocale("sv_SE")
        self._voice = None
        self._rate = 0.0
        self._state = TtsState.Ready
        self._error = ""
        self._tmp = tempfile.mkdtemp(prefix="cwp_piper_")
        import atexit
        atexit.register(shutil.rmtree, self._tmp, True)
        self._ready: dict[str, str] = {}         # text → wav
        self._queue: list[str] = []
        self._busy = False
        self._running_text: str | None = None
        self._proc = None
        self._gen = 0
        self._want: str | None = None            # texten som ska spelas så fort den är klar
        self._cur_wav: str | None = None
        self._held: str | None = None            # klar wav som väntar på att uppspelningen återupptas
        self._starts: list[tuple[int, int]] = []
        self._last_word = -1
        self._paused = False
        self._n = 0
        self._player = None
        self._synthDone.connect(self._on_synth)
        self._set_default_voice()

    # --- Qt-lika frågor ---
    def state(self):
        return self._state

    def errorString(self) -> str:
        return self._error

    def engineCapabilities(self):
        return 1

    def availableLocales(self) -> list:
        seen, out = set(), []
        for v in self._voices:
            if v.lang not in seen:
                seen.add(v.lang)
                out.append(QLocale(v.lang))
        return out

    def locale(self):
        return self._locale

    def availableVoices(self) -> list:
        return [v for v in self._voices if v.lang == self._locale.name()]

    def voice(self):
        return self._voice if self._voice is not None else PiperVoice("", "")

    def setLocale(self, loc):
        self._locale = loc
        vs = self.availableVoices()
        self._voice = vs[0] if vs else None

    def setVoice(self, voice):
        self._voice = next((v for v in self._voices if v.name() == voice.name()), self._voice)
        self._invalidate()

    def setRate(self, rate: float):
        self._rate = float(rate)
        self._invalidate()                       # färdiga bitar har gammal hastighet

    def _invalidate(self):
        self._gen += 1
        self._queue.clear()
        self._ready.clear()
        pr = self._proc
        if pr is not None and self._busy:
            try:
                pr.kill()
            except Exception:
                pass

    def _set_default_voice(self):
        sv = [v for v in self._voices if v.lang == "sv_SE"]
        pick = sv or self._voices
        if pick:
            self._voice = pick[0]
            self._locale = QLocale(pick[0].lang)

    # --- syntes ---
    def _set_state(self, st):
        if st != self._state:
            self._state = st
            self.stateChanged.emit(st)

    def _enqueue(self, text: str, front: bool = False):
        if text in self._queue:
            if not front:
                return
            self._queue.remove(text)
        self._queue.insert(0 if front else len(self._queue), text)
        self._next_synth()

    def _next_synth(self):
        """Kör högst en Piper-process i taget (annars tar de all processorkraft och programmet blir segt)."""
        if self._busy or not self._queue or self._voice is None:
            return
        text = self._queue.pop(0)
        self._busy = True
        self._running_text = text
        voice, rate, gen, exe = self._voice, self._rate, self._gen, piper_exe()
        self._n += 1
        out = os.path.join(self._tmp, f"p{self._n}.wav")

        def work():
            err = ""
            try:
                if exe is None:
                    raise RuntimeError("Piper är inte installerat")
                cmd = [exe, "--model", voice.path, "--output_file", out,
                       "--length_scale", f"{1.0 / piper_speed(rate):.3f}"]
                kw = {}
                if os.name == "nt":
                    kw["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0) | 0x00004000   # BELOW_NORMAL
                else:
                    kw["preexec_fn"] = lambda: os.nice(10)
                pr = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      cwd=os.path.dirname(exe), **kw)
                self._proc = pr
                _o, e = pr.communicate(text.encode("utf-8"), timeout=600)
                if pr.returncode != 0 or not os.path.isfile(out):
                    lines = (e or b"").decode("utf-8", "replace").strip().splitlines()
                    err = lines[-1] if lines else "Piper avbröts"
            except Exception as ex:
                err = str(ex) or "Piper misslyckades"
            try:
                self._synthDone.emit(text, out if not err else "", err, gen)
            except RuntimeError:                 # motorn hann tas bort
                pass

        threading.Thread(target=work, daemon=True).start()

    def prefetch(self, text: str):
        if text in self._ready or text == self._running_text or self._voice is None or not text.strip():
            return
        self._enqueue(text)

    def say(self, text: str):
        self._want = text
        self._held = None
        self._paused = False
        self._set_state(TtsState.Speaking)
        if text in self._ready:
            self._start_play(text)
        elif self._voice is None:
            self._fail("Ingen Piper-röst är installerad")
        elif text != self._running_text:
            self._enqueue(text, front=True)

    def _on_synth(self, text: str, wav: str, err: str, gen: int = -1):
        self._busy = False
        self._running_text = None
        if gen != self._gen:                     # gammalt jobb (stoppat eller annan röst/hastighet)
            if wav:
                try:
                    os.remove(wav)
                except OSError:
                    pass
            self._next_synth()
            return
        if err:
            if text == self._want:
                self._fail(err)
            self._next_synth()
            return
        self._ready[text] = wav
        if text == self._want and self._cur_wav is None:
            if self._paused:
                self._held = text
            else:
                self._start_play(text)
        self._next_synth()

    def _fail(self, msg: str):
        self._error = msg
        self._want = None
        self._set_state(TtsState.Error)
        self.errorOccurred.emit(0, msg)

    # --- uppspelning ---
    def _make_player(self):
        if self._player is None:
            self._player = (self.PLAYER_FACTORY or QtWavPlayer)(self)
            self._player.position.connect(self._on_pos)
            self._player.finished.connect(self._on_finished)
            self._player.failed.connect(self._fail)
        return self._player

    def _start_play(self, text: str):
        wav = self._ready.get(text)
        if not wav:
            return
        try:
            pl = self._make_player()
        except Exception as e:
            self._fail(f"Uppspelning går inte att starta: {e}")
            return
        self._cur_wav = wav
        self._starts = [(m.start(), len(m.group())) for m in re.finditer(r"\S+", text)]
        self._last_word = -1
        self._cum = piper_word_offsets([text[s0:s0 + ln] for s0, ln in self._starts])
        try:
            import wave
            with wave.open(wav, "rb") as w:
                self._dur_ms = max(1, int(w.getnframes() * 1000 / max(1, w.getframerate())))
        except Exception:
            self._dur_ms = 0
        pl.play(wav)
        self._on_pos(0)

    def _on_pos(self, ms: int):
        if self._cur_wav is None or not self._starts or self._paused:
            return
        dur = self._dur_ms
        if dur <= 0:
            try:
                dur = int(self._player.duration())
            except Exception:
                dur = 0
        if dur <= 0:
            return                               # längden okänd ännu – vänta på nästa positionssignal
        frac = min(0.9999, max(0.0, ms / dur))
        k = max(0, bisect_right(self._cum, frac) - 1)
        if k != self._last_word:
            self._last_word = k
            s, ln = self._starts[k]
            self.sayingWord.emit("", 0, s, ln)

    def _on_finished(self):
        wav, self._cur_wav = self._cur_wav, None
        self._ready = {t: w for t, w in self._ready.items() if w != wav}
        if wav:
            try:
                os.remove(wav)
            except OSError:
                pass
        self._want = None
        self._set_state(TtsState.Ready)

    def pause(self):
        if self._state != TtsState.Speaking:
            return
        self._paused = True
        if self._cur_wav is not None and self._player is not None:
            self._player.pause()
        self._set_state(TtsState.Paused)

    def resume(self):
        if self._state != TtsState.Paused:
            return
        self._paused = False
        self._set_state(TtsState.Speaking)
        if self._cur_wav is not None and self._player is not None:
            self._player.resume()
        elif self._held is not None:
            t, self._held = self._held, None
            self._start_play(t)

    def stop(self):
        self._want = None
        self._held = None
        self._paused = False
        if self._player is not None and self._cur_wav is not None:
            try:
                self._player.stop()
            except Exception:
                pass
        self._cur_wav = None
        for w in list(self._ready.values()):
            try:
                os.remove(w)
            except OSError:
                pass
        self._invalidate()
        self._set_state(TtsState.Ready)

    def cleanup(self):
        self.stop()
        shutil.rmtree(self._tmp, ignore_errors=True)


class PiperSetupWorker(QThread):
    """Hämtar Piper och valda röster i bakgrunden. progress(text, procent), done(felmeddelande eller '')."""
    progress = pyqtSignal(str, int)
    done = pyqtSignal(str)

    def __init__(self, voices: list[str], install_exe: bool, parent=None):
        super().__init__(parent)
        self.voices = voices
        self.install_exe = install_exe
        self._cancel = False

    def cancel(self):
        self._cancel = True

    @staticmethod
    def exe_url() -> str:
        base = f"https://github.com/rhasspy/piper/releases/download/{PIPER_RELEASE}/"
        if os.name == "nt":
            return base + "piper_windows_amd64.zip"
        if sys.platform == "darwin":
            return base + ("piper_macos_aarch64.tar.gz" if platform.machine() == "arm64" else "piper_macos_x64.tar.gz")
        return base + ("piper_linux_aarch64.tar.gz" if platform.machine() in ("aarch64", "arm64")
                       else "piper_linux_x86_64.tar.gz")

    def _download(self, url: str, dest: str, label: str):
        tmp = dest + ".part"
        req = urllib.request.Request(url, headers={"User-Agent": "CompleteWriterPro"})
        with urllib.request.urlopen(req, timeout=60) as r, open(tmp, "wb") as f:
            total = int(r.headers.get("Content-Length") or 0)
            got = 0
            while True:
                if self._cancel:
                    raise RuntimeError("Avbrutet")
                chunk = r.read(1 << 20)
                if not chunk:
                    break
                f.write(chunk)
                got += len(chunk)
                self.progress.emit(label, int(got * 100 / total) if total else 0)
        os.replace(tmp, dest)

    def run(self):
        err = ""
        try:
            d = piper_dir()
            os.makedirs(os.path.join(d, "voices"), exist_ok=True)
            if self.install_exe:
                url = self.exe_url()
                arc = os.path.join(d, os.path.basename(url))
                self._download(url, arc, "Hämtar Piper …")
                self.progress.emit("Packar upp Piper …", 100)
                if arc.endswith(".zip"):
                    with zipfile.ZipFile(arc) as z:
                        z.extractall(d)
                else:
                    import tarfile
                    with tarfile.open(arc) as t:
                        t.extractall(d)
                os.remove(arc)
                exe = piper_exe()
                if exe and os.name != "nt":
                    os.chmod(exe, 0o755)
            for path in self.voices:
                base = os.path.basename(path)
                for ext in (".onnx.json", ".onnx"):
                    self._download(f"{PIPER_VOICES_URL}/{path}{ext}",
                                   os.path.join(d, "voices", base + ext), f"Hämtar röst {base}{ext} …")
        except Exception as e:
            err = str(e) or "Hämtningen misslyckades"
        self.done.emit(err)


class PiperSetupDialog(QDialog):
    """Låter användaren hämta Piper och röster en gång; därefter fungerar allt utan internet."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Piper – offlineröster")
        self.setMinimumWidth(520)
        lay = QVBoxLayout(self)
        info = QLabel(
            "Piper läser upp med neurala röster helt offline. Internet behövs bara nu, för att hämta programmet "
            "(ca 25 MB) och rösterna. Rösterna sparas i:\n" + piper_dir() + "\n\n"
            "Kontrollera rösternas licens på respektive modellkort innan du använder dem utanför privat bruk.")
        info.setWordWrap(True)
        lay.addWidget(info)
        have = {n for n, _f in piper_voice_files()}
        self.boxes: list[tuple[QCheckBox, str]] = []
        for label, _lang, path, mb in PIPER_CATALOG:
            name = os.path.basename(path)
            cb = QCheckBox(f"{label} – ca {mb} MB" + ("  (finns redan)" if name in have else ""))
            cb.setChecked(name not in have and "high" not in name)
            lay.addWidget(cb)
            self.boxes.append((cb, path))
        self.status = QLabel("")
        lay.addWidget(self.status)
        from PyQt6.QtWidgets import QProgressBar
        self.bar = QProgressBar()
        self.bar.setRange(0, 100)
        self.bar.setVisible(False)
        lay.addWidget(self.bar)
        row = QHBoxLayout()
        self.btn_go = QPushButton("Hämta")
        self.btn_close = QPushButton("Stäng")
        row.addStretch(1)
        row.addWidget(self.btn_go)
        row.addWidget(self.btn_close)
        lay.addLayout(row)
        self.btn_close.clicked.connect(self._close)
        self.btn_go.clicked.connect(self.start)
        self.worker: PiperSetupWorker | None = None
        self.ok = False

    def start(self):
        paths = [p for cb, p in self.boxes if cb.isChecked()]
        need_exe = piper_exe() is None
        if not paths and not need_exe:
            self.status.setText("Inget valt att hämta.")
            return
        self.btn_go.setEnabled(False)
        self.bar.setVisible(True)
        self.worker = PiperSetupWorker(paths, need_exe, self)
        self.worker.progress.connect(lambda t, pct: (self.status.setText(t), self.bar.setValue(pct)))
        self.worker.done.connect(self._finished)
        self.worker.start()

    def _finished(self, err: str):
        self.btn_go.setEnabled(True)
        self.bar.setVisible(False)
        if err:
            self.status.setText("Misslyckades: " + err)
        else:
            self.ok = piper_available()
            self.status.setText("Klart – Piper är redo." if self.ok else "Hämtat, men Piper hittades inte i mappen.")

    def _close(self):
        if self.worker is not None and self.worker.isRunning():
            self.worker.cancel()
            self.worker.wait(3000)
        self.accept()

    def reject(self):
        self._close()



def tts_chunks(words: list, indices, max_chars: int = 900) -> list[tuple[str, list]]:
    """Delar upp ord (i läsordning) i bitar att läsa upp. Varje bit är (text, spans) där spans = [(start, slut, [ordindex])],
    så att ordet motorn läser just nu kan markeras i PDF:en. Avstavade ord ('exem-' + 'pel') läses som ett ord."""
    idx = list(indices)
    chunks: list[tuple[str, list]] = []
    parts: list[str] = []
    spans: list = []
    length = 0
    prev_block = None
    prev_text = ""
    i = 0
    while i < len(idx):
        k = idx[i]
        w = words[k]
        token = w[4]
        group = [k]
        if i + 1 < len(idx):
            nx = words[idx[i + 1]]
            head = token.rstrip("-\u00ad")
            if (len(token) > 2 and token[-1] in "-\u00ad" and head[-1:].isalpha() and nx[6] != w[6]
                    and nx[5] == w[5] and nx[4][:1].islower() and nx[4].lower() not in _TTS_NO_MERGE):
                token = head + nx[4]
                group.append(idx[i + 1])
                i += 1
        if parts:
            sep = "\n" if w[5] != prev_block else " "
            ends_sentence = prev_text[-1:] in ".!?:;"
            if (length >= max_chars and ends_sentence) or length >= max_chars * 2:
                chunks.append(("".join(parts), spans))
                parts, spans, length = [], [], 0
                sep = ""
        else:
            sep = ""
        if sep:
            parts.append(sep)
            length += len(sep)
        spans.append((length, length + len(token), group))
        parts.append(token)
        length += len(token)
        prev_block = w[5]
        prev_text = token
        i += 1
    if parts:
        chunks.append(("".join(parts), spans))
    return chunks


class PdfTab(QWidget):
    @property
    def pdf_bytes(self) -> bytes:
        return self._pdf_bytes

    @pdf_bytes.setter
    def pdf_bytes(self, value: bytes):
        self._pdf_bytes = value
        self._pdf_stamp = uuid.uuid4().hex     # nytt innehåll → nytt stämpelvärde för spar-cachen

    tagSelected = pyqtSignal(str)
    contentChanged = pyqtSignal()
    viewStateChanged = pyqtSignal()
    sendToBoard = pyqtSignal(object)

    MAX_RENDER_PIXELS = 24_000_000
    TTS_ENGINE: str | None = None        # tester sätter "mock"; annars används systemets standardmotor

    def __init__(self, title: str = "PDF"):
        super().__init__()
        self.doc_title = title
        self.uid = str(uuid.uuid4())
        self.doc = None
        self.pdf_bytes = b""
        self.pdf_name = ""
        self.current_page = 0
        self.segments: list[dict] = []

        self._words_cache: OrderedDict[int, list] = OrderedDict()
        self._index_cache: dict[int, tuple] = {}
        self._page_sizes: list[tuple[float, float]] = []
        self._fit_pending = False
        self._ocr_words: dict[int, list] = {}
        self._find_hits: list[dict] = []
        self._find_query = ""
        self._find_pos = -1
        self._syncing_page_spin = False

        # Talsyntes (skapas först när man trycker på "Läs upp")
        self._tts = None
        self._tts_active = False        # en uppläsning pågår (även pausad)
        self._tts_paused = False
        self._tts_jobs: list[tuple[int, str, list]] = []     # kvarvarande bitar: (sida, text, spans)
        self._tts_now: tuple[int, str, list] | None = None
        self._tts_starts: list[int] = []
        self._tts_gen = 0

        # Bakgrundsindexering av text (sök) sker i små steg så GUI:t aldrig fryser.
        self._index_next = 0
        self._index_timer = QTimer(self)
        self._index_timer.setSingleShot(True)
        self._index_timer.timeout.connect(self._index_tick)

        self._init_ui()
        self._show_empty_state()

    def _init_ui(self):
        layout = QVBoxLayout(self)
        layout.setContentsMargins(10, 10, 10, 6)
        layout.setSpacing(6)

        toolbar = QHBoxLayout()
        toolbar.setSpacing(6)

        btn_open = QPushButton("Öppna PDF/e-bok")
        btn_open.clicked.connect(self.open_pdf_dialog)
        toolbar.addWidget(btn_open)

        _add_separator(toolbar)

        self.btn_prev = QPushButton("Föregående")
        self.btn_prev.clicked.connect(self.prev_page)
        toolbar.addWidget(self.btn_prev)

        self.page_label = QLabel("Sida – / –")
        self.page_label.setMinimumWidth(96)
        self.page_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        toolbar.addWidget(self.page_label)

        self.btn_next = QPushButton("Nästa")
        self.btn_next.clicked.connect(self.next_page)
        toolbar.addWidget(self.btn_next)

        self.page_spin = QSpinBox()
        self.page_spin.setRange(1, 1)
        self.page_spin.setKeyboardTracking(False)
        self.page_spin.setToolTip("Gå till sida (Ctrl+G)")
        self.page_spin.setPrefix("Gå till ")
        self.page_spin.valueChanged.connect(self._on_page_spin)
        toolbar.addWidget(self.page_spin)

        self.btn_outline = QPushButton("Innehåll")
        self.btn_outline.setCheckable(True)
        self.btn_outline.setToolTip("Visa PDF:ens innehållsförteckning")
        self.btn_outline.toggled.connect(self._on_outline_toggled)
        toolbar.addWidget(self.btn_outline)

        _add_separator(toolbar)

        self.btn_zoom_out = QPushButton("Zooma ut")
        self.btn_zoom_out.clicked.connect(self.zoom_out)
        toolbar.addWidget(self.btn_zoom_out)

        self.btn_zoom_in = QPushButton("Zooma in")
        self.btn_zoom_in.clicked.connect(self.zoom_in)
        toolbar.addWidget(self.btn_zoom_in)

        self.btn_zoom_reset = QPushButton("100 %")
        self.btn_zoom_reset.setToolTip("Återställ zoom till 100 %")
        self.btn_zoom_reset.clicked.connect(self.zoom_reset)
        toolbar.addWidget(self.btn_zoom_reset)

        self.btn_fit = QPushButton("Anpassa bredd")
        self.btn_fit.setToolTip("Anpassa sidans bredd till fönstret")
        self.btn_fit.clicked.connect(self.fit_width)
        toolbar.addWidget(self.btn_fit)

        _add_separator(toolbar)

        self.btn_tag = QPushButton("Tagga markering")
        self.btn_tag.setProperty("accent", True)
        self.btn_tag.clicked.connect(self.tag_selection)
        toolbar.addWidget(self.btn_tag)

        self.btn_remove_tag = QPushButton("Rensa tagg")
        self.btn_remove_tag.clicked.connect(self.remove_tags_from_selection)
        toolbar.addWidget(self.btn_remove_tag)

        self.btn_ocr = QPushButton("OCR")
        self.btn_ocr.setToolTip("Gör text i skannade sidor sökbar och markerbar (kräver Tesseract)")
        ocr_menu = QMenu(self)
        ocr_menu.addAction("Kör OCR på aktuell sida", lambda: self.run_ocr([self.current_page]))
        ocr_menu.addAction("Kör OCR på hela dokumentet...", lambda: self.run_ocr(None))
        self.btn_ocr.setMenu(ocr_menu)
        self.btn_ocr.setVisible(self.ocr_available())
        toolbar.addWidget(self.btn_ocr)

        toolbar.addStretch()
        layout.addWidget(_scrolling_row(toolbar))

        find_bar = QHBoxLayout()
        find_bar.setSpacing(6)
        self.find_input = QLineEdit()
        self.find_input.setPlaceholderText("Sök i den här PDF:en... (Enter = nästa träff, Skift+F3 = föregående)")
        self.find_input.setClearButtonEnabled(True)
        self.find_input.returnPressed.connect(self.find_next)
        self.find_input.textChanged.connect(self._on_find_text_changed)
        find_bar.addWidget(self.find_input, 1)
        self.btn_find_prev = QPushButton("◀ Föregående träff")
        self.btn_find_prev.clicked.connect(self.find_prev)
        find_bar.addWidget(self.btn_find_prev)
        self.btn_find_next = QPushButton("Nästa träff ▶")
        self.btn_find_next.clicked.connect(self.find_next)
        find_bar.addWidget(self.btn_find_next)
        self.find_label = QLabel("")
        self.find_label.setMinimumWidth(90)
        self.find_label.setStyleSheet("color: #8f97a8; font-size: 12px;")
        find_bar.addWidget(self.find_label)

        self.btn_tts = QPushButton("Läs upp")
        self.btn_tts.setToolTip("Läs upp PDF:en med talsyntes – från markeringen, annars från aktuell sida")
        self.btn_tts.clicked.connect(self.tts_toggle)
        find_bar.addWidget(self.btn_tts)
        self.btn_tts_stop = QPushButton("■ Stopp")
        self.btn_tts_stop.setToolTip("Avbryt uppläsningen")
        self.btn_tts_stop.clicked.connect(self.tts_stop)
        find_bar.addWidget(self.btn_tts_stop)
        self.btn_tts_menu = QPushButton("Röst ▾")
        self.btn_tts_menu.setToolTip("Motor, hastighet, språk och röst för uppläsningen")
        self.tts_menu = QMenu(self)
        self.tts_menu.aboutToShow.connect(self._fill_tts_menu)
        self.btn_tts_menu.setMenu(self.tts_menu)
        find_bar.addWidget(self.btn_tts_menu)
        for b in (self.btn_tts, self.btn_tts_stop, self.btn_tts_menu):
            b.setVisible(QTextToSpeech is not None or piper_available())
        layout.addWidget(_scrolling_row(find_bar))

        hint_bar = QHBoxLayout()
        hint = QLabel(
            "Kontinuerlig skrollning • Dra: Markera text • Dubbelklick: Markera ord • Skroll: Zooma • "
            "Ctrl/Shift+Skroll: Rulla • Mittknapp: Panorera"
        )
        hint.setStyleSheet("color: #8a92a2; font-size: 11px;")
        hint.setProperty("cwChrome", True)
        hint.setWordWrap(True)
        hint_bar.addWidget(hint)
        hint_bar.addStretch()
        layout.addLayout(hint_bar)

        self.view = PdfPageView()
        self.view.zoomChanged.connect(self._on_zoom_changed)
        self.view.pageStepRequested.connect(lambda step: self.goto_page(self.current_page + step))
        self.view.activePageChanged.connect(self._on_active_page_scrolled)
        self.view.tagsClicked.connect(self._on_tags_clicked)
        self.view.contextRequested.connect(self._on_context_requested)
        self.view.shown.connect(self._on_view_shown)
        self.view.resized.connect(self._on_view_resized)
        self._auto_fit = False
        self._fitting = False
        self._fit_timer = QTimer(self)
        self._fit_timer.setSingleShot(True)
        self._fit_timer.setInterval(60)
        self._fit_timer.timeout.connect(lambda: self.fit_width(only_if_changed=True))

        self.outline = QTreeWidget()
        self.outline.setHeaderHidden(True)
        self.outline.setMinimumWidth(170)
        self.outline.itemClicked.connect(self._on_outline_clicked)
        self.outline.hide()
        self.body_split = QSplitter(Qt.Orientation.Horizontal)
        self.body_split.addWidget(self.outline)
        self.body_split.addWidget(self.view)
        self.body_split.setStretchFactor(0, 0)
        self.body_split.setStretchFactor(1, 1)
        self.body_split.setCollapsible(1, False)
        self.body_split.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.view.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        layout.addWidget(self.body_split, 1)   # all överskjutande höjd går till PDF-vyn, aldrig till verktygsraderna

        for seq, slot in (("F3", self.find_next), ("Shift+F3", self.find_prev), ("Ctrl+G", self._focus_page_spin)):
            sc_x = QShortcut(QKeySequence(seq), self)
            sc_x.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
            sc_x.activated.connect(slot)

        for std_key, slot in [
            (QKeySequence.StandardKey.ZoomIn, self.zoom_in),
            (QKeySequence.StandardKey.ZoomOut, self.zoom_out),
        ]:
            sc = QShortcut(QKeySequence(std_key), self)
            sc.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
            sc.activated.connect(slot)
        sc_reset = QShortcut(QKeySequence("Ctrl+0"), self)
        sc_reset.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_reset.activated.connect(self.zoom_reset)

    def _show_empty_state(self):
        self.view.show_message("Ingen PDF öppen.\nKlicka på 'Öppna PDF/e-bok' för att välja en PDF eller en EPUB.")
        self._update_controls()

    def _update_controls(self):
        has_doc = self.doc is not None
        total = self.doc.page_count if has_doc else 0
        if has_doc:
            self.page_label.setText(f"Sida {self.current_page + 1} / {total}")
        else:
            self.page_label.setText("Sida – / –")
        self.btn_prev.setEnabled(has_doc and self.current_page > 0)
        self.btn_next.setEnabled(has_doc and self.current_page < total - 1)
        for b in (self.btn_zoom_in, self.btn_zoom_out, self.btn_zoom_reset, self.btn_fit,
                  self.btn_tag, self.btn_remove_tag, self.btn_ocr, self.btn_find_next,
                  self.btn_find_prev, self.page_spin, self.find_input, self.btn_tts):
            b.setEnabled(has_doc)
        self.btn_tts_stop.setEnabled(has_doc and self._tts_active)
        self._syncing_page_spin = True
        self.page_spin.blockSignals(True)
        self.page_spin.setRange(1, max(1, total))
        self.page_spin.setValue(self.current_page + 1 if has_doc else 1)
        self.page_spin.blockSignals(False)
        self._syncing_page_spin = False
        self.viewStateChanged.emit()

    def _on_active_page_scrolled(self, page_idx: int):
        if self.doc is not None and 0 <= page_idx < self.doc.page_count and page_idx != self.current_page:
            self.current_page = page_idx
            self._update_controls()

    def has_document(self) -> bool:
        return self.doc is not None

    def page_count(self) -> int:
        return self.doc.page_count if self.doc is not None else 0

    def close_document(self):
        self.tts_stop()
        self._index_timer.stop()
        self._fit_timer.stop()
        self._fit_pending = False
        self._auto_fit = False
        if self.doc is not None:
            try:
                self.doc.close()
            except Exception:
                pass
        self.doc = None
        self.pdf_bytes = b""
        self._words_cache.clear()
        self._index_cache.clear()
        self._page_sizes = []
        self._index_next = 0
        self._ocr_words.clear()
        self._find_hits = []
        self.outline.clear()
        self.outline.hide()

    def _warn_missing_fitz(self):
        QMessageBox.critical(
            self, "PyMuPDF saknas",
            "PDF-läsaren kräver biblioteket PyMuPDF.\nInstallera det med:  pip install pymupdf"
        )

    def open_pdf_dialog(self):
        if fitz is None:
            self._warn_missing_fitz()
            return
        path, _ = QFileDialog.getOpenFileName(self, "Öppna PDF eller e-bok", "",
                                              "PDF och e-böcker (*.pdf *.epub);;PDF-filer (*.pdf);;E-böcker (*.epub);;Alla filer (*)")
        if not path:
            return
        if self.segments:
            reply = QMessageBox.question(
                self, "Byt PDF",
                "Den här fliken har taggar kopplade till nuvarande PDF. "
                "Om du öppnar en annan PDF tas de bort. Vill du fortsätta?",
                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                QMessageBox.StandardButton.No
            )
            if reply != QMessageBox.StandardButton.Yes:
                return
        try:
            with open(path, "rb") as f:
                data = f.read()
        except Exception as e:
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte öppna filen: {e}")
            return
        name = os.path.basename(path)
        if path.lower().endswith(".epub"):
            data = self._convert_epub(data, name)
            if data is None:
                return
        if self.load_pdf_bytes(data, name, fit=True, clear_tags=True):
            self.contentChanged.emit()

    def _convert_epub(self, data: bytes, name: str) -> bytes | None:
        """EPUB → PDF med bokens egen formatering. Visar ett felmeddelande och ger None om det inte går."""
        QApplication.setOverrideCursor(Qt.CursorShape.WaitCursor)
        try:
            pdf, _title = epub_to_pdf_bytes(data)
        except EpubError as e:
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, "E-bok", f"{name}: {e}")
            return None
        QApplication.restoreOverrideCursor()
        return pdf

    def load_pdf_bytes(self, data: bytes, name: str, fit: bool = False,
                       clear_tags: bool = True, show: bool = True) -> bool:
        if fitz is None:
            self._warn_missing_fitz()
            return False
        try:
            doc = fitz.open(stream=data, filetype="pdf")
        except Exception as e:
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte öppna PDF-filen: {e}")
            return False

        if doc.needs_pass:
            pw, ok = QInputDialog.getText(
                self, "Lösenord krävs",
                f"PDF-filen \"{name}\" är lösenordsskyddad. Ange lösenord:",
                QLineEdit.EchoMode.Password
            )
            if not ok or not doc.authenticate(pw):
                doc.close()
                QMessageBox.critical(self, "Fel vid laddning", "Fel lösenord eller så avbröts inmatningen.")
                return False

        if doc.page_count == 0:
            doc.close()
            QMessageBox.critical(self, "Fel vid laddning", "PDF-filen innehåller inga sidor.")
            return False

        self.close_document()
        self.doc = doc
        self.pdf_bytes = data
        self.pdf_name = name
        if clear_tags:
            self.segments = []
        self.current_page = 0
        if show:
            self.show_continuous_document(scroll_to_page=0)
            if fit:
                self._auto_fit = True
                QTimer.singleShot(0, self.fit_width)
                QTimer.singleShot(250, lambda: self.fit_width(only_if_changed=True) if self._auto_fit else None)
        return True

    WORDS_CACHE_PAGES = 120

    def _convert_words(self, page, raw) -> list[tuple]:
        mat = page.rotation_matrix if page.rotation else None
        words = []
        for w in raw:
            x0, y0, x1, y1, text, block, line, wno = w[:8]
            if not text.strip():
                continue
            if mat is not None:
                r = fitz.Rect(x0, y0, x1, y1) * mat
                r.normalize()
                x0, y0, x1, y1 = r.x0, r.y0, r.x1, r.y1
            words.append((float(x0), float(y0), float(x1), float(y1), text, int(block), int(line), int(wno)))
        return words

    def _extract_words(self, page_idx: int) -> list[tuple]:
        ocr = self._ocr_words.get(page_idx)
        if ocr is not None:
            return ocr
        page = self.doc.load_page(page_idx)
        return self._convert_words(page, page.get_text("words"))

    # ---------- Talsyntes ----------
    @staticmethod
    def _tts_settings() -> QSettings:
        return QSettings("CompleteWriterPro", "CompleteWriterPro")

    def _tts_use_piper(self) -> bool:
        return self._tts_settings().value("tts/engine", "qt", type=str) == "piper" and piper_available()

    def _tts_engine(self):
        """Skapar talsyntesen första gången. Returnerar None (och visar ett meddelande) om den inte går att använda."""
        if self._tts is not None:
            return self._tts
        if self._tts_use_piper():
            t = PiperEngine(self)
            st = self._tts_settings()
            wanted = st.value("tts/piper_locale", "", type=str)
            loc = next((l for l in t.availableLocales() if l.name() == wanted), None)
            if loc is not None:
                t.setLocale(loc)
            vn = st.value("tts/piper_voice", "", type=str)
            for v in t.availableVoices():
                if v.name() == vn:
                    t.setVoice(v)
                    break
            t.setRate(float(st.value("tts/rate", 0.0, type=float)))
            t.stateChanged.connect(self._on_tts_state)
            t.sayingWord.connect(self._on_tts_word)
            t.errorOccurred.connect(self._on_tts_error)
            self._tts = t
            return t
        if QTextToSpeech is None:
            self.find_label.setText("Talsyntes saknas")
            return None
        try:
            t = QTextToSpeech(self.TTS_ENGINE, self) if self.TTS_ENGINE else QTextToSpeech(self)
        except Exception:
            t = None
        if t is None or _tts_is(t.state(), "Error"):
            self.find_label.setText("Ingen talsyntes tillgänglig på den här datorn")
            return None
        st = self._tts_settings()
        wanted = st.value("tts/locale", "", type=str)
        locales = list(t.availableLocales())
        loc = next((l for l in locales if l.name() == wanted), None)
        if loc is None:
            loc = next((l for l in locales if l.language() == QLocale.Language.Swedish), None)
        if loc is not None:
            t.setLocale(loc)
        voice_name = st.value("tts/voice", "", type=str)
        for v in t.availableVoices():
            if v.name() == voice_name:
                t.setVoice(v)
                break
        try:
            t.setRate(float(st.value("tts/rate", 0.0, type=float)))
        except Exception:
            pass
        t.stateChanged.connect(self._on_tts_state)
        t.sayingWord.connect(self._on_tts_word)
        t.errorOccurred.connect(self._on_tts_error)
        self._tts = t
        return t

    def tts_has_swedish(self) -> bool:
        t = self._tts_engine()
        return bool(t) and any(l.language() == QLocale.Language.Swedish for l in t.availableLocales())

    def _tts_can_pause(self) -> bool:
        t = self._tts
        if isinstance(t, PiperEngine):
            return True
        try:
            return bool(t.engineCapabilities() & QTextToSpeech.Capability.PauseResume)
        except Exception:
            return True

    def _set_tts_buttons(self):
        if not self._tts_active:
            self.btn_tts.setText("Läs upp")
        elif self._tts_paused:
            self.btn_tts.setText("Fortsätt")
        else:
            self.btn_tts.setText("Pausa" if self._tts_can_pause() else "Stoppa")
        self.btn_tts_stop.setEnabled(self.doc is not None and self._tts_active)

    def tts_toggle(self):
        """Läs upp / pausa / fortsätt med samma knapp."""
        if not self._tts_active:
            self.tts_start()
        elif self._tts_paused:
            self.tts_resume()
        elif self._tts_can_pause():
            self.tts_pause()
        else:
            self.tts_stop()

    def tts_start(self, selection_only: bool = False) -> bool:
        if self.doc is None:
            return False
        t = self._tts_engine()
        if t is None:
            return False
        self.tts_stop()
        sel = self._selection_info()
        pages: list[tuple[int, list[int]]] = []
        if selection_only:
            if sel is None:
                self.find_label.setText("Markera text först")
                return False
            page_idx, idxs = sel
            pages.append((page_idx, sorted(idxs)))
        else:
            first = self.current_page
            first_idx = None
            if sel is not None:
                first, idxs = sel
                first_idx = min(idxs)
            for pg in range(first, self.doc.page_count):
                words = self._page_words(pg)
                ids = list(range(len(words)))
                if pg == first and first_idx is not None:
                    ids = [i for i in ids if i >= first_idx]
                if ids:
                    pages.append((pg, ids))
        jobs: list[tuple[int, str, list]] = []
        for pg, ids in pages:
            words = self._page_words(pg)
            for text, spans in tts_chunks(words, ids, max_chars=300 if isinstance(t, PiperEngine) else 900):
                if text.strip():
                    jobs.append((pg, text, spans))
        if not jobs:
            self.find_label.setText("Ingen text att läsa upp (skannad PDF? Prova OCR)")
            return False
        self._tts_jobs = jobs
        self._tts_active = True
        self._tts_paused = False
        self._tts_gen += 1
        self.find_label.setText("")
        self._set_tts_buttons()
        self._tts_next()
        return True

    def _tts_next(self):
        if not self._tts_active:
            return
        if not self._tts_jobs:
            self.tts_stop()
            return
        page_idx, text, spans = self._tts_jobs.pop(0)
        self._tts_now = (page_idx, text, spans)
        self._tts_starts = [s[0] for s in spans]
        if page_idx != self.current_page and 0 <= page_idx < self.page_count():
            self.view.scroll_to_page(page_idx)
        gen = self._tts_gen
        if spans:
            self._tts_highlight_span(0)
        if self._tts is not None and gen == self._tts_gen:
            self._tts.say(text)
            if hasattr(self._tts, "prefetch"):
                for _pg, nxt, _sp in self._tts_jobs[:1]:
                    self._tts.prefetch(nxt)                       # Piper förbereder nästa bit under tiden
                self.find_label.setText("Piper skapar ljud …")

    def _tts_highlight_span(self, k: int):
        if self._tts_now is None:
            return
        page_idx, _text, spans = self._tts_now
        words = self._page_words(page_idx)
        ids = [i for i in spans[k][2] if i < len(words)]
        if ids:
            self.view.set_tts_highlight(page_idx, _merge_word_rects(words, ids))

    def _on_tts_word(self, _word, _id, start, _length):
        if not self._tts_active or self._tts_now is None or not self._tts_starts:
            return
        if self.find_label.text() == "Piper skapar ljud …":
            self.find_label.setText("")
        k = bisect_right(self._tts_starts, start) - 1
        if 0 <= k < len(self._tts_now[2]):
            self._tts_highlight_span(k)

    def _on_tts_state(self, state):
        if not self._tts_active or self._tts_paused:
            return
        if _tts_is(state, "Ready"):
            QTimer.singleShot(0, self._tts_after_ready)

    def _tts_after_ready(self):
        # motorn blev klar med biten – läs nästa (om uppläsningen inte avbrutits under tiden)
        if self._tts_active and not self._tts_paused and self._tts is not None \
                and _tts_is(self._tts.state(), "Ready"):
            self._tts_next()

    def _on_tts_error(self, *_args):
        msg = self._tts.errorString() if self._tts is not None else ""
        self.tts_stop()
        self.find_label.setText("Talsyntesen gav ett fel" + (f": {msg}" if msg else ""))

    def tts_pause(self):
        if self._tts_active and not self._tts_paused and self._tts is not None:
            self._tts_paused = True
            self._tts.pause()
            self._set_tts_buttons()

    def tts_resume(self):
        if self._tts_active and self._tts_paused and self._tts is not None:
            self._tts_paused = False
            self._tts.resume()
            self._set_tts_buttons()
            if _tts_is(self._tts.state(), "Ready"):     # motorn hann bli klar medan den var pausad
                QTimer.singleShot(0, self._tts_after_ready)

    def tts_stop(self):
        was = self._tts_active
        self._tts_active = False
        self._tts_paused = False
        self._tts_jobs = []
        self._tts_now = None
        self._tts_starts = []
        self._tts_gen += 1
        if self._tts is not None and was:
            try:
                self._tts.stop()
            except Exception:
                pass
        if hasattr(self, "find_label") and self.find_label.text() == "Piper skapar ljud …":
            self.find_label.setText("")
        if hasattr(self, "view"):
            self.view.clear_tts_highlight()
        if hasattr(self, "btn_tts"):
            self._set_tts_buttons()

    def set_tts_rate(self, rate: float):
        self._tts_settings().setValue("tts/rate", float(rate))
        if self._tts is not None:
            self._tts.setRate(float(rate))

    @staticmethod
    def _tts_best_locale(cands: list):
        """Bland flera varianter av samma språk (en_US, en_GB …) väljs sv_SE / en_US / en_GB i första hand."""
        pref = {"sv_SE", "en_US", "en_GB"}
        for l in cands:
            if l.name() in pref:
                return l
        return cands[0]

    def set_tts_locale(self, loc: QLocale):
        t = self._tts_engine()
        if t is None:
            return
        t.setLocale(loc)
        pre = "piper_" if isinstance(t, PiperEngine) else ""
        self._tts_settings().setValue("tts/" + pre + "locale", loc.name())
        self._tts_settings().remove("tts/" + pre + "voice")

    def set_tts_voice(self, voice):
        t = self._tts_engine()
        if t is None:
            return
        t.setVoice(voice)
        pre = "piper_" if isinstance(t, PiperEngine) else ""
        self._tts_settings().setValue("tts/" + pre + "voice", voice.name())

    def set_tts_engine_kind(self, kind: str):
        """'qt' = systemets röster, 'piper' = Piper. Byter motor (och stoppar pågående uppläsning)."""
        if kind == "piper" and not piper_available():
            if not self.install_piper():
                return
        self.tts_stop()
        self._tts_settings().setValue("tts/engine", kind)
        old, self._tts = self._tts, None
        if old is not None:
            if isinstance(old, PiperEngine):
                old.cleanup()
            old.deleteLater()
        for b in (self.btn_tts, self.btn_tts_stop, self.btn_tts_menu):
            b.setVisible(True)

    def install_piper(self) -> bool:
        dlg = PiperSetupDialog(self)
        dlg.exec()
        for b in (self.btn_tts, self.btn_tts_stop, self.btn_tts_menu):
            b.setVisible(QTextToSpeech is not None or piper_available())
        return piper_available()

    def _fill_tts_menu(self):
        m = self.tts_menu
        m.clear()
        eng_menu = m.addMenu("Motor")
        kind = "piper" if self._tts_use_piper() else "qt"
        for label, k, ok in (("Systemets röster", "qt", QTextToSpeech is not None),
                             ("Piper (offline, neurala röster)", "piper", True)):
            a = eng_menu.addAction(label)
            a.setCheckable(True)
            a.setChecked(kind == k)
            a.setEnabled(ok)
            a.triggered.connect(lambda _c=False, kk=k: self.set_tts_engine_kind(kk))
        eng_menu.addSeparator()
        eng_menu.addAction("Hämta Piper och röster…", self.install_piper)
        m.addSeparator()
        t = self._tts_engine()
        if t is None:
            m.addAction("Ingen talsyntes tillgänglig").setEnabled(False)
            return
        m.addAction("Läs bara markeringen", lambda: self.tts_start(selection_only=True)).setEnabled(
            self.doc is not None and self.view.has_selection())
        m.addSeparator()
        cur_rate = float(self._tts_settings().value("tts/rate", 0.0, type=float))
        rate_menu = m.addMenu("Hastighet")
        for label, val in _TTS_RATES:
            a = rate_menu.addAction(label)
            a.setCheckable(True)
            a.setChecked(abs(val - cur_rate) < 0.05)
            a.triggered.connect(lambda _c=False, v=val: self.set_tts_rate(v))
        lang_menu = m.addMenu("Språk")
        cur_lang = t.locale().language()
        have = list(t.availableLocales())
        for label, lang in (("Svenska", QLocale.Language.Swedish), ("Engelska", QLocale.Language.English)):
            cands = [l for l in have if l.language() == lang]
            a = lang_menu.addAction(label if cands else f"{label} (ingen röst installerad)")
            a.setEnabled(bool(cands))
            a.setCheckable(True)
            a.setChecked(cur_lang == lang)
            if cands:
                best = self._tts_best_locale(cands)
                a.triggered.connect(lambda _c=False, l=best: self.set_tts_locale(l))
        voice_menu = m.addMenu("Röst")
        cur_voice = t.voice().name()
        voices = list(t.availableVoices())
        for v in voices:
            a = voice_menu.addAction(v.name())
            a.setCheckable(True)
            a.setChecked(v.name() == cur_voice)
            a.triggered.connect(lambda _c=False, vv=v: self.set_tts_voice(vv))
        if not voices:
            voice_menu.addAction("Inga röster för det här språket").setEnabled(False)

    # ---------- OCR (valfritt, kräver Tesseract) ----------
    @staticmethod
    def ocr_available() -> bool:
        return fitz is not None and shutil.which("tesseract") is not None

    @staticmethod
    def _ocr_language() -> str:
        try:
            out = subprocess.run(["tesseract", "--list-langs"], capture_output=True, text=True, timeout=10).stdout
            langs = {ln.strip() for ln in out.splitlines()[1:] if ln.strip()}
        except Exception:
            return "eng"
        wanted = [l for l in ("swe", "eng") if l in langs]
        return "+".join(wanted) if wanted else (sorted(langs)[0] if langs else "eng")

    def _ocr_one_page(self, page_idx: int, lang: str) -> list[tuple]:
        page = self.doc.load_page(page_idx)
        tp = page.get_textpage_ocr(language=lang, dpi=200, full=True)
        return self._convert_words(page, page.get_text("words", textpage=tp))

    def run_ocr(self, pages: list[int] | None):
        if self.doc is None:
            return
        if not self.ocr_available():
            QMessageBox.information(
                self, "OCR saknas",
                "OCR kräver programmet Tesseract (https://github.com/tesseract-ocr/tesseract) "
                "i din PATH. Installera det och starta om programmet."
            )
            return
        targets = list(range(self.doc.page_count)) if pages is None else list(pages)
        lang = self._ocr_language()
        from PyQt6.QtWidgets import QProgressDialog
        dlg = QProgressDialog("Läser text med OCR...", "Avbryt", 0, len(targets), self)
        dlg.setWindowModality(Qt.WindowModality.WindowModal)
        dlg.setMinimumDuration(0)
        done = 0
        for n, page_idx in enumerate(targets):
            dlg.setValue(n)
            QApplication.processEvents()
            if dlg.wasCanceled():
                break
            try:
                self._ocr_words[page_idx] = self._ocr_one_page(page_idx, lang)
                done += 1
            except Exception as e:
                QMessageBox.warning(self, "OCR misslyckades", f"Sida {page_idx + 1}: {e}")
                break
        dlg.setValue(len(targets))
        self._words_cache.clear()
        self._index_cache.clear()
        self._index_next = 0
        self.view.clear_selection()
        self._on_find_text_changed(self.find_input.text())
        self.status_note = f"OCR klar för {done} sida(or)"
        self.viewStateChanged.emit()

    def _page_words(self, page_idx: int) -> list[tuple]:
        if self.doc is None or not (0 <= page_idx < self.doc.page_count):
            return []
        cached = self._words_cache.get(page_idx)
        if cached is not None:
            self._words_cache.move_to_end(page_idx)
            return cached
        words = self._extract_words(page_idx)
        self._words_cache[page_idx] = words
        while len(self._words_cache) > self.WORDS_CACHE_PAGES:
            self._words_cache.popitem(last=False)
        return words

    def _render_page(self, page_idx: int, target: float | None = None):
        page = self.doc.load_page(page_idx)
        if target is None:
            target = self.view.zoom * (self.devicePixelRatioF() or 1.0)
        rect = page.rect
        scale = target
        pixels = (rect.width * target) * (rect.height * target)
        if pixels > self.MAX_RENDER_PIXELS:
            scale = target * math.sqrt(self.MAX_RENDER_PIXELS / pixels)
        pix = page.get_pixmap(matrix=fitz.Matrix(scale, scale), alpha=False)
        img = QImage(pix.samples, pix.width, pix.height, pix.stride, QImage.Format.Format_RGB888).copy()
        return QPixmap.fromImage(img), pix.width / rect.width

    def show_continuous_document(self, scroll_to_page: int | None = 0):
        if self.doc is None:
            return

        if not self._page_sizes:
            self._page_sizes = []
            for p_idx in range(self.doc.page_count):
                r = self.doc.load_page(p_idx).rect
                self._page_sizes.append((float(r.width), float(r.height)))

        page_specs = [
            {"index": i, "width": w, "height": h}
            for i, (w, h) in enumerate(self._page_sizes)
        ]
        self.view.set_continuous_pages(page_specs, self._page_words, self._render_page)
        self._refresh_highlights()
        self._build_outline()
        self._on_find_text_changed()

        if scroll_to_page is not None:
            self.current_page = max(0, min(scroll_to_page, self.doc.page_count - 1))
            self.view.scroll_to_page(self.current_page)

        self._update_controls()
        self._index_next = 0
        self._index_timer.start(600)

    def _index_tick(self):
        if self.doc is None:
            return
        t0 = time.perf_counter()
        total = self.doc.page_count
        while self._index_next < total and (time.perf_counter() - t0) < 0.012:
            self._page_index(self._index_next)
            self._index_next += 1
        if self._index_next < total:
            self._index_timer.start(8)

    def _on_page_spin(self, value: int):
        if not self._syncing_page_spin:
            self.goto_page(value - 1)
            self.view.setFocus()

    def _focus_page_spin(self):
        self.page_spin.setFocus()
        self.page_spin.selectAll()

    def _build_outline(self):
        self.outline.clear()
        entries = []
        try:
            entries = self.doc.get_toc(simple=True) if self.doc is not None else []
        except Exception:
            entries = []
        stack: list[tuple[int, QTreeWidgetItem]] = []
        for lvl, title, page in entries:
            item = QTreeWidgetItem([str(title).strip() or "(utan rubrik)"])
            item.setData(0, Qt.ItemDataRole.UserRole, max(0, int(page) - 1))
            item.setToolTip(0, f"Sida {page}")
            while stack and stack[-1][0] >= lvl:
                stack.pop()
            if stack:
                stack[-1][1].addChild(item)
            else:
                self.outline.addTopLevelItem(item)
            stack.append((lvl, item))
        self.outline.expandToDepth(0)
        has = self.outline.topLevelItemCount() > 0
        self.btn_outline.setEnabled(has)
        self.btn_outline.setToolTip("Visa PDF:ens innehållsförteckning" if has
                                    else "Den här PDF:en har ingen innehållsförteckning")
        self.outline.setVisible(has and self.btn_outline.isChecked())

    def _on_outline_clicked(self, item: QTreeWidgetItem, _col: int):
        page = item.data(0, Qt.ItemDataRole.UserRole)
        if page is not None:
            self.goto_page(int(page))

    def _on_find_text_changed(self, _text: str = ""):
        self._find_hits = []
        self._find_query = ""
        self._find_pos = -1
        self.find_label.setText("")
        self.view.clear_search_highlight()

    def _run_find(self):
        q = self.find_input.text().strip()
        if q == self._find_query and self._find_hits:
            return
        self._find_query = q
        self._find_hits = self.search_text(q, limit=5000) if q else []
        self._find_pos = -1
        if q and not self._find_hits:
            self.find_label.setText("Inga träffar")

    def _step_find(self, direction: int):
        if self.doc is None:
            return
        self._run_find()
        if not self._find_hits:
            return
        if self._find_pos < 0:
            # börja vid aktuell sida
            cur = self.current_page
            pages = [h["page"] for h in self._find_hits]
            if direction > 0:
                self._find_pos = next((i for i, pg in enumerate(pages) if pg >= cur), 0)
            else:
                self._find_pos = max([i for i, pg in enumerate(pages) if pg <= cur] or [len(pages) - 1])
        else:
            self._find_pos = (self._find_pos + direction) % len(self._find_hits)
        hit = self._find_hits[self._find_pos]
        self.find_label.setText(f"{self._find_pos + 1} / {len(self._find_hits)}")
        self.jump_to(hit["page"], hit["rects"])

    def find_next(self):
        self._step_find(1)

    def find_prev(self):
        self._step_find(-1)

    def _on_view_shown(self):
        self.layout().invalidate()
        self.layout().activate()
        if self._fit_pending:
            self._fit_pending = False
            self.fit_width()
        self._apply_split_sizes()

    def _apply_split_sizes(self):
        """Innehållsförteckningen får en fast, smal bredd; PDF-vyn tar resten."""
        total = max(self.body_split.width(), 400)
        if self.outline.isVisible():
            side = min(260, max(170, total // 5))
            self.body_split.setSizes([side, total - side])
        else:
            self.body_split.setSizes([0, total])

    def _on_outline_toggled(self, on: bool):
        self.outline.setVisible(on and self.outline.topLevelItemCount() > 0)
        self._apply_split_sizes()

    def _on_view_resized(self):
        # Medan "anpassa bredd" gäller följer zoomen med när fönstret/panelen får sin slutliga storlek.
        if self._auto_fit and self.doc is not None:
            self._fit_timer.start()

    def _on_zoom_changed(self, _zoom: float):
        if not self._fitting:
            self._auto_fit = False      # användaren zoomar själv
        self.viewStateChanged.emit()

    def goto_page(self, page_idx: int):
        if self.doc is None:
            return
        page_idx = max(0, min(page_idx, self.doc.page_count - 1))
        self.current_page = page_idx
        self.view.scroll_to_page(page_idx)
        self._update_controls()

    def prev_page(self):
        self.goto_page(self.current_page - 1)

    def next_page(self):
        self.goto_page(self.current_page + 1)

    def zoom_in(self):
        self.view.zoom_to(self.view.zoom * 1.25)

    def zoom_out(self):
        self.view.zoom_to(self.view.zoom / 1.25)

    def zoom_reset(self):
        self.view.zoom_to(1.0)

    def fit_width(self, only_if_changed: bool = False):
        if self.doc is None or not self.view.has_page():
            return
        if not self.view.isVisible():
            self._fit_pending = True
            self._auto_fit = True
            return
        max_page_w = self.view.max_page_width()
        avail = max(100, self.view.viewport().width())
        target = min(avail / (max_page_w + 2 * PdfPageView.PAGE_MARGIN), 3.0)
        if only_if_changed and abs(target - self.view.zoom) / max(self.view.zoom, 1e-6) < 0.004:
            return
        self._auto_fit = True
        self._fitting = True
        try:
            self.view.zoom_to(target)
        finally:
            self._fitting = False

    def _refresh_highlights(self):
        by_page: dict[int, list[dict]] = {}
        for s in self.segments:
            if s["tags"]:
                by_page.setdefault(s["page"], []).append(s)
        self.view.set_tag_highlights(by_page)

    def _seg_words(self, seg: dict, words: list) -> frozenset:
        cached = seg.get("_w")
        if cached is None:
            found = set()
            for i, w in enumerate(words):
                cx = (w[0] + w[2]) * 0.5
                cy = (w[1] + w[3]) * 0.5
                for r in seg["rects"]:
                    if r[0] <= cx <= r[2] and r[1] <= cy <= r[3]:
                        found.add(i)
                        break
            cached = frozenset(found)
            seg["_w"] = cached
        return cached

    def _build_segment(self, page_idx: int, words: list, indices, tags: list[str]) -> dict:
        idx = sorted(indices)
        return {
            "page": page_idx,
            "tags": list(tags),
            "text": _words_text(words, idx),
            "rects": _merge_word_rects(words, idx),
            "context": _line_context(words, idx),
            "_w": frozenset(idx),
        }

    def _selection_info(self) -> tuple[int, set[int]] | None:
        sel = self.view.selection_range()
        if sel is None:
            return None
        page_idx, i0, i1 = sel
        return page_idx, set(range(i0, i1 + 1))

    def _existing_tags_for(self, page_idx: int, sel: set[int], words: list) -> list[str]:
        tags: list[str] = []
        for s in self.segments:
            if s["page"] != page_idx:
                continue
            if self._seg_words(s, words) & sel:
                for t in s["tags"]:
                    if t not in tags:
                        tags.append(t)
        return tags

    def _apply_tags(self, page_idx: int, words: list, sel: set[int], new_tags: list[str]) -> bool:
        changed = bool(new_tags)
        others = [s for s in self.segments if s["page"] != page_idx]
        result: list[dict] = []
        for s in self.segments:
            if s["page"] != page_idx:
                continue
            sw = self._seg_words(s, words)
            if sw & sel:
                changed = True
                for run in _index_runs(sw - sel):
                    result.append(self._build_segment(page_idx, words, run, s["tags"]))
            else:
                result.append(s)
        if new_tags:
            result.append(self._build_segment(page_idx, words, sel, new_tags))
        self.segments = others + result
        return changed

    def tag_selection(self):
        if self.doc is None:
            return
        info = self._selection_info()
        if not info:
            QMessageBox.information(self, "Ingen markering", "Markera ett ord eller en mening först.")
            return
        page_idx, sel = info
        words = self._page_words(page_idx)
        existing = self._existing_tags_for(page_idx, sel, words)
        new_tags = ask_tags(
            self, "Hantera taggar",
            "Taggar separerade med kommatecken (lämna tomt för att rensa):", existing
        )
        if new_tags is None:
            return
        if self._apply_tags(page_idx, words, sel, new_tags):
            self._refresh_highlights()
            self.view.clear_selection()
            self.contentChanged.emit()

    def remove_tags_from_selection(self):
        if self.doc is None:
            return
        info = self._selection_info()
        if not info:
            QMessageBox.information(self, "Ingen markering", "Markera den taggade text du vill rensa taggar från.")
            return
        page_idx, sel = info
        words = self._page_words(page_idx)
        if self._apply_tags(page_idx, words, sel, []):
            self._refresh_highlights()
            self.view.clear_selection()
            self.contentChanged.emit()

    def _emit_send_to_board(self):
        info = self._selection_info()
        sel = self.view.selection_range()
        if not info or sel is None:
            return
        text = self.view.selected_text().strip()
        if not text:
            return
        page_idx, _i0, _i1 = sel
        words = self._page_words(page_idx)
        rects = _merge_word_rects(words, sorted(info[1]))
        tags = self._existing_tags_for(page_idx, info[1], words)
        self.sendToBoard.emit({
            "text": text, "tags": tags,
            "source": {"kind": "pdf", "uid": self.uid, "title": f"{self.doc_title}, s. {page_idx + 1}",
                       "page": page_idx, "rects": rects},
        })

    def replace_tag(self, old: str, new: str | None = None) -> int:
        count = 0
        for s in self.segments:
            if old in s["tags"]:
                s["tags"] = _replace_in_list(s["tags"], old, new)
                count += 1
        if count:
            self.segments = [s for s in self.segments if s["tags"]]
            self._refresh_highlights()
            self.contentChanged.emit()
        return count

    def _remove_segments(self, targets: list[dict]):
        ids = {id(s) for s in targets}
        self.segments = [s for s in self.segments if id(s) not in ids]
        self._refresh_highlights()
        self.contentChanged.emit()

    def _on_tags_clicked(self, tags: list, global_pos: QPoint):
        if len(tags) == 1:
            self.tagSelected.emit(tags[0])
            return
        menu = QMenu(self)
        for t in tags:
            act = QAction(f"Visa #{t}", self)
            act.triggered.connect(lambda _, tag=t: self.tagSelected.emit(tag))
            menu.addAction(act)
        menu.exec(global_pos)

    def _on_context_requested(self, page_idx: int, local_pos: QPointF, global_pos: QPoint):
        scene_pos = QPointF(local_pos)
        if 0 <= page_idx < len(self.view._pages):
            p_info = self.view._pages[page_idx]
            scene_pos = QPointF(local_pos.x() + p_info["x_left"], local_pos.y() + p_info["y_top"])

        segs = self.view.segments_at(scene_pos)
        tags = self.view.tags_at(scene_pos)
        info = self._selection_info()
        words = self._page_words(page_idx) if self.doc is not None else []

        menu = QMenu(self)
        if info:
            act_copy = menu.addAction("Kopiera markerad text")
            act_copy.triggered.connect(lambda: QApplication.clipboard().setText(self.view.selected_text()))
            act_tag = menu.addAction("Tagga markering...")
            act_tag.triggered.connect(self.tag_selection)
            act_send = menu.addAction("Skicka markering till anslagstavla")
            act_send.triggered.connect(self._emit_send_to_board)

        if tags:
            if not menu.isEmpty():
                menu.addSeparator()
            for t in tags:
                act_show = menu.addAction(f"Visa översikt för #{t}")
                act_show.triggered.connect(lambda _, tag=t: self.tagSelected.emit(tag))
            act_del_seg = menu.addAction("Ta bort taggar från denna markering")
            act_del_seg.triggered.connect(lambda _, targets=list(segs): self._remove_segments(targets))
        elif info and info[0] == page_idx and self._existing_tags_for(page_idx, info[1], words):
            menu.addSeparator()
            act_del_sel = menu.addAction("Ta bort taggar i markerad text")
            act_del_sel.triggered.connect(self.remove_tags_from_selection)

        if not menu.isEmpty():
            menu.exec(global_pos)

    def _page_index(self, page_idx: int):
        """Returnerar (sammanfogad text, gemener, ordstarter). Ordlistan hämtas först vid träff."""
        cached = self._index_cache.get(page_idx)
        if cached is not None:
            return cached
        words = self._words_cache.get(page_idx)
        if words is None:
            words = self._extract_words(page_idx)
        starts = []
        pos = 0
        for w in words:
            starts.append(pos)
            pos += len(w[4]) + 1
        joined = " ".join(w[4] for w in words)
        lower = joined.lower()
        if len(lower) != len(joined):
            lower = joined
        cached = (joined, lower, starts)
        self._index_cache[page_idx] = cached
        return cached

    def search_text(self, query: str, limit: int = 200) -> list[dict]:
        if self.doc is None:
            return []
        q = " ".join(query.strip().lower().split())
        if not q:
            return []
        results: list[dict] = []
        for p in range(self.doc.page_count):
            joined, lower, starts = self._page_index(p)
            if not starts:
                continue
            words = None
            start_idx = 0
            while True:
                at = lower.find(q, start_idx)
                if at == -1:
                    break
                end = at + len(q)
                i0 = max(0, bisect_right(starts, at) - 1)
                i1 = max(i0, bisect_right(starts, end - 1) - 1)
                if words is None:
                    words = self._page_words(p)
                s_start = max(0, at - 35)
                s_end = min(len(joined), end + 35)
                prefix = "…" if s_start > 0 else ""
                suffix = "…" if s_end < len(joined) else ""
                results.append({
                    "page": p,
                    "rects": _merge_word_rects(words, range(i0, i1 + 1)),
                    "snippet": f"{prefix}{joined[s_start:s_end]}{suffix}".strip(),
                    "doc_title": self.doc_title
                })
                if len(results) >= limit:
                    return results
                start_idx = at + max(1, len(q))
        return results

    def jump_to(self, page_idx: int, rects: list):
        if self.doc is None or not (0 <= page_idx < self.doc.page_count):
            return
        if not self.view.has_page():
            self.show_continuous_document(scroll_to_page=None)
        self.current_page = page_idx
        self.view.set_search_highlight(page_idx, rects)
        if rects and page_idx < len(self.view._pages):
            p_info = self.view._pages[page_idx]
            ox, oy = p_info["x_left"], p_info["y_top"]
            union = QRectF(
                rects[0][0] + ox, rects[0][1] + oy,
                rects[0][2] - rects[0][0], rects[0][3] - rects[0][1]
            )
            for r in rects[1:]:
                union = union.united(QRectF(r[0] + ox, r[1] + oy, r[2] - r[0], r[3] - r[1]))
            center = union.center()
            QTimer.singleShot(0, lambda c=center: self.view.centerOn(c))
        else:
            QTimer.singleShot(0, lambda p=page_idx: self.view.scroll_to_page(p))
        self._update_controls()
        self.view.setFocus()

    def get_all_tagged_segments(self) -> list[dict]:
        def sort_key(s):
            first = s["rects"][0] if s["rects"] else [0, 0, 0, 0]
            return (s["page"], first[1], first[0])

        results = []
        for s in sorted(self.segments, key=sort_key):
            if not s["tags"]:
                continue
            results.append({
                "tags": list(s["tags"]),
                "text": s["text"],
                "page": s["page"],
                "rects": [list(r) for r in s["rects"]],
                "context": s.get("context") or s["text"],
                "doc_title": self.doc_title
            })
        return results

    def get_data(self) -> dict:
        return {
            "title": self.doc_title,
            "uid": self.uid,
            "pdf_name": self.pdf_name,
            "pdf_b64": (_asset_or_b64(("pdf", self.uid, self._pdf_stamp), ".pdf", lambda: self.pdf_bytes)
                        if self.pdf_bytes else ""),
            "current_page": self.current_page,
            "zoom": self.view.zoom,
            "tagged_segments": [
                {
                    "page": s["page"],
                    "tags": list(s["tags"]),
                    "text": s["text"],
                    "rects": [[float(v) for v in r] for r in s["rects"]],
                    "context": s.get("context", "")
                }
                for s in self.segments if s["tags"]
            ]
        }

    def load_data(self, data: dict):
        self.doc_title = data.get("title", self.doc_title)
        self.uid = data.get("uid") or self.uid
        self.pdf_name = data.get("pdf_name", "")
        self.segments = []
        b64 = data.get("pdf_b64", "")
        if not b64:
            self.close_document()
            self._show_empty_state()
            return
        try:
            raw = base64.b64decode(b64)
        except Exception as e:
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte avkoda PDF-data för \"{self.doc_title}\": {e}")
            self.close_document()
            self._show_empty_state()
            return

        if not self.load_pdf_bytes(raw, self.pdf_name, fit=False, clear_tags=True, show=False):
            self._show_empty_state()
            return

        total = self.doc.page_count
        segs = []
        for s in data.get("tagged_segments", []):
            tags = _parse_tags(s.get("tags"))
            try:
                page = int(s.get("page", 0))
                rects = [[float(v) for v in r[:4]] for r in s.get("rects", []) if len(r) >= 4]
            except (TypeError, ValueError):
                continue
            if tags and rects and 0 <= page < total:
                segs.append({
                    "page": page,
                    "tags": tags,
                    "text": str(s.get("text", "")),
                    "rects": rects,
                    "context": str(s.get("context", "")) or str(s.get("text", ""))
                })
        self.segments = segs

        try:
            zoom = float(data.get("zoom", 1.0))
        except (TypeError, ValueError):
            zoom = 1.0
        self.view.zoom_to(zoom)
        try:
            page = int(data.get("current_page", 0))
        except (TypeError, ValueError):
            page = 0
        self.show_continuous_document(scroll_to_page=page)


class _SpellHighlighter(QSyntaxHighlighter):
    _WORD = QRegularExpression(r"[\p{L}][\p{L}'’-]*")

    def __init__(self, document, dictionary):
        super().__init__(document)
        self._dict = dictionary
        self._fmt = QTextCharFormat()
        self._fmt.setUnderlineStyle(QTextCharFormat.UnderlineStyle.SpellCheckUnderline)
        self._fmt.setUnderlineColor(QColor("#e05a47"))

    def highlightBlock(self, text: str):
        it = self._WORD.globalMatch(text)
        while it.hasNext():
            m = it.next()
            word = m.captured(0)
            if len(word) > 2 and not self._dict.check(word):
                self.setFormat(m.capturedStart(0), m.capturedLength(0), self._fmt)


# =====================================================================
# EXPORT AV MANUS
# =====================================================================

def _strip_tag_formats(doc: QTextDocument):
    cur = QTextCursor(doc)
    spans = []
    block = doc.begin()
    while block.isValid():
        it = block.begin()
        while not it.atEnd():
            frag = it.fragment()
            if frag.isValid() and _parse_tags(frag.charFormat().property(TAG_PROPERTY)):
                spans.append((frag.position(), frag.length()))
            it += 1
        block = block.next()
    clear = QTextCharFormat()
    clear.setProperty(TAG_PROPERTY, "")
    clear.setUnderlineStyle(QTextCharFormat.UnderlineStyle.NoUnderline)
    clear.setBackground(QColor(0, 0, 0, 0))
    cur.beginEditBlock()
    for pos, length in spans:
        cur.setPosition(pos)
        cur.setPosition(pos + length, QTextCursor.MoveMode.KeepAnchor)
        cur.mergeCharFormat(clear)
    cur.endEditBlock()


def _export_image(ed, name: str):
    """Bild för export. Formler ritas om i svart: exporterade dokument har vitt papper, och formelbilderna
    i editorn är ljusa när pappret är mörkt."""
    src = math_source_from_name(name)
    if src is not None:
        bg = math_bg_from_name(name)
        img = render_latex(src, "#000000", 16.0, bg, math_fg_from_name(name) if bg else "")
        if img is not None:
            return img
    return ed.editor.image_original(name)


def _image_names(doc: QTextDocument) -> list[str]:
    names: list[str] = []
    block = doc.begin()
    while block.isValid():
        it = block.begin()
        while not it.atEnd():
            frag = it.fragment()
            if frag.isValid() and frag.charFormat().isImageFormat():
                n = frag.charFormat().toImageFormat().name()
                if n and n not in names:
                    names.append(n)
            it += 1
        block = block.next()
    return names


def build_export_document(editors: list) -> QTextDocument:
    """Slår ihop valda textflikar till ett dokument (kapitelrubrik + text, sidbrytning mellan kapitel)."""
    out = QTextDocument()
    out.setDefaultFont(QFont("Georgia", 12))
    cur = QTextCursor(out)
    for i, ed in enumerate(editors):
        src = ed.editor.document()
        for name in _image_names(src):
            img = _export_image(ed, name)
            if img is not None:
                out.addResource(QTextDocument.ResourceType.ImageResource, QUrl(name), img)
        bf = QTextBlockFormat()
        bf.setHeadingLevel(1)
        if i > 0:
            bf.setPageBreakPolicy(QTextFormat.PageBreakFlag.PageBreak_AlwaysBefore)
        if i == 0:
            cur.setBlockFormat(bf)
        else:
            cur.insertBlock(bf)
        cf = QTextCharFormat()
        cf.setFontWeight(QFont.Weight.Bold)
        cf.setFontPointSize(26)
        cur.insertText(ed.doc_title, cf)
        cur.insertBlock(QTextBlockFormat(), QTextCharFormat())
        first_dst = cur.block()
        cur.insertFragment(QTextDocumentFragment(src))
        # Qt tappar styckeformat (rubriknivå, justering) vid insertFragment – återställ blockvis.
        s_block, d_block = src.begin(), first_dst
        while s_block.isValid() and d_block.isValid():
            bf2 = QTextBlockFormat(s_block.blockFormat())
            bf2.setPageBreakPolicy(QTextFormat.PageBreakFlag.PageBreak_Auto)
            QTextCursor(d_block).setBlockFormat(bf2)
            s_block, d_block = s_block.next(), d_block.next()
    _strip_tag_formats(out)
    return out


def _png_bytes(img: QImage) -> bytes:
    buf = QBuffer()
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    img.save(buf, "PNG")
    return bytes(buf.data())


def export_manuscript(editors: list, path: str):
    ext = os.path.splitext(path)[1].lower()
    if not editors:
        raise ValueError("Inga kapitel valda.")

    if ext == ".txt":
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n\n".join(f"{ed.doc_title}\n{'=' * len(ed.doc_title)}\n\n{ed.editor.toPlainText()}" for ed in editors))
        return

    if ext == ".docx":
        _export_docx(editors, path)
        return

    doc = build_export_document(editors)
    if ext == ".md":
        md_text = doc.toMarkdown()
        names = _image_names(doc)
        if names:
            folder = os.path.splitext(path)[0] + "_bilder"
            os.makedirs(folder, exist_ok=True)
            for name in names:
                res = doc.resource(QTextDocument.ResourceType.ImageResource, QUrl(name))
                if isinstance(res, QImage):
                    with open(os.path.join(folder, name + ".png"), "wb") as f_img:
                        f_img.write(_png_bytes(res))
                    md_text = md_text.replace(f"]({name})", f"]({os.path.basename(folder)}/{name}.png)")
        with open(path, "w", encoding="utf-8") as f:
            f.write(md_text)
    elif ext in (".html", ".htm"):
        html_text = doc.toHtml()
        for name in _image_names(doc):
            res = doc.resource(QTextDocument.ResourceType.ImageResource, QUrl(name))
            if isinstance(res, QImage):
                uri = "data:image/png;base64," + base64.b64encode(_png_bytes(res)).decode("ascii")
                html_text = html_text.replace(f'src="{name}"', f'src="{uri}"')
        with open(path, "w", encoding="utf-8") as f:
            f.write(html_text)
    elif ext == ".odt":
        writer = QTextDocumentWriter(path, b"ODF")
        if not writer.write(doc):
            raise OSError("Kunde inte skriva ODT-filen.")
    elif ext == ".pdf":
        writer = QPdfWriter(path)
        writer.setPageSize(QPageSize(QPageSize.PageSizeId.A4))
        writer.setPageMargins(QMarginsF(22, 22, 22, 22), QPageLayout.Unit.Millimeter)
        doc.print(writer)
    else:
        raise ValueError(f"Okänt filformat: {ext}")


def _export_docx(editors: list, path: str):
    try:
        import docx
        from docx.shared import Pt, Inches
        from docx.enum.text import WD_ALIGN_PARAGRAPH
    except ImportError:
        raise RuntimeError("Word-export kräver paketet python-docx:  pip install python-docx\n"
                           "(Du kan under tiden exportera som .odt, som Word också öppnar.)")
    d = docx.Document()
    for i, ed in enumerate(editors):
        if i > 0:
            d.add_page_break()
        d.add_heading(ed.doc_title, 1)
        block = ed.editor.document().begin()
        while block.isValid():
            lvl = block.blockFormat().headingLevel()
            para = d.add_heading("", min(lvl + 1, 4)) if lvl > 0 else d.add_paragraph()
            align = block.blockFormat().alignment()
            if align & Qt.AlignmentFlag.AlignHCenter:
                para.alignment = WD_ALIGN_PARAGRAPH.CENTER
            elif align & Qt.AlignmentFlag.AlignRight:
                para.alignment = WD_ALIGN_PARAGRAPH.RIGHT
            elif align & Qt.AlignmentFlag.AlignJustify:
                para.alignment = WD_ALIGN_PARAGRAPH.JUSTIFY
            it = block.begin()
            while not it.atEnd():
                frag = it.fragment()
                if frag.isValid():
                    cf = frag.charFormat()
                    if cf.isImageFormat():
                        img = _export_image(ed, cf.toImageFormat().name())
                        if img is not None and not img.isNull():
                            width_in = min(6.0, max(0.5, (cf.toImageFormat().width() or img.width()) / 96.0))
                            para.add_run().add_picture(io.BytesIO(_png_bytes(img)), width=Inches(width_in))
                    else:
                        run = para.add_run(frag.text().replace("\u2028", "\n"))
                        if lvl == 0:
                            run.bold = cf.fontWeight() >= 600
                            if cf.fontPointSize() > 0:
                                run.font.size = Pt(cf.fontPointSize())
                        run.italic = bool(cf.fontItalic())
                        run.underline = cf.underlineStyle() == QTextCharFormat.UnderlineStyle.SingleUnderline
                it += 1
            block = block.next()
    d.save(path)


# =====================================================================
# TAGGÖVERSIKT-FLIK
# =====================================================================

class TagOverviewTab(QWidget):
    jumpToEditor = pyqtSignal(object, int, int)
    jumpToBoard = pyqtSignal(object, str)
    jumpToPdf = pyqtSignal(object, int, object)
    jumpToInbox = pyqtSignal(str)
    manageRequested = pyqtSignal()

    def __init__(self, get_editors_cb, get_boards_cb, get_pdfs_cb=None):
        super().__init__()
        self.get_editors_cb = get_editors_cb
        self.get_boards_cb = get_boards_cb
        self.get_pdfs_cb = get_pdfs_cb or (lambda: [])
        self.current_tag = ""
        self.source_filter = "all"
        self._editors_cache = []
        self._boards_cache = []
        self._pdfs_cache = []
        self._pdf_entries = []
        self.get_note_cb = lambda tag: ""
        self.set_note_cb = None
        self.get_inbox_cb = lambda: []           # inkorgens taggade inlägg (sätts av MainWindow)
        self.get_defined_cb = lambda: set()      # förskapade taggar (sätts av MainWindow)
        self.add_defined_cb = None
        self._init_ui()

    def _init_ui(self):
        layout = QVBoxLayout(self)
        layout.setContentsMargins(12, 12, 12, 10)
        layout.setSpacing(10)

        top_bar = QHBoxLayout()
        top_bar.setSpacing(8)
        top_bar.addWidget(QLabel("Tagg:"))

        self.tag_selector = QComboBox()
        self.tag_selector.setMinimumWidth(200)
        self.tag_selector.currentTextChanged.connect(self._on_tag_changed)
        top_bar.addWidget(self.tag_selector)

        top_bar.addWidget(QLabel("Källa:"))
        self.filter_combo = QComboBox()
        self.filter_combo.addItem("Alla källor", "all")
        self.filter_combo.addItem("Endast textdokument", "editor")
        self.filter_combo.addItem("Endast anslagstavlor", "board")
        self.filter_combo.addItem("Endast PDF-dokument", "pdf")
        self.filter_combo.addItem("Endast inkorgen", "inbox")
        self.filter_combo.currentIndexChanged.connect(self._on_filter_changed)
        top_bar.addWidget(self.filter_combo)

        btn_refresh = QPushButton("Uppdatera")
        btn_refresh.clicked.connect(lambda: self.refresh_view(self.current_tag))
        top_bar.addWidget(btn_refresh)

        self.btn_note = QPushButton("Anteckning om taggen...")
        self.btn_note.setToolTip("Skriv en definition eller anteckning som hör till den här taggen")
        self.btn_note.clicked.connect(self.edit_tag_note)
        top_bar.addWidget(self.btn_note)

        self.btn_manage = QPushButton("Hantera taggar...")
        self.btn_manage.clicked.connect(lambda: self.manageRequested.emit())
        top_bar.addWidget(self.btn_manage)

        top_bar.addStretch()
        layout.addWidget(_scrolling_row(top_bar))

        create_bar = QHBoxLayout()
        create_bar.setSpacing(8)
        create_bar.addWidget(QLabel("Skapa tagg i förväg:"))
        self.new_tag_edit = QLineEdit()
        self.new_tag_edit.setPlaceholderText("Namn, eller flera separerade med kommatecken")
        self.new_tag_edit.setMinimumWidth(260)
        self.new_tag_edit.returnPressed.connect(self.create_tags_from_input)
        create_bar.addWidget(self.new_tag_edit)
        self.btn_create_tag = QPushButton("Skapa tagg")
        self.btn_create_tag.setProperty("accent", True)
        self.btn_create_tag.setToolTip("Taggen blir tillgänglig i taggdialogerna och visas här även innan den används")
        self.btn_create_tag.clicked.connect(self.create_tags_from_input)
        create_bar.addWidget(self.btn_create_tag)
        create_bar.addStretch()
        layout.addWidget(_scrolling_row(create_bar))

        self.browser = QTextBrowser()
        self.browser.setOpenLinks(False)
        self.browser.anchorClicked.connect(self._on_link_clicked)
        self.browser.setStyleSheet("""
            QTextBrowser {
                background-color: #181b20;
                color: #e2e6ed;
                border: 1px solid #2b303a;
                border-radius: 4px;
                padding: 24px 28px;
                font-size: 14px;
            }
        """)
        layout.addWidget(self.browser)

    def _collect_items(self):
        self._editors_cache = list(self.get_editors_cb())
        self._boards_cache = list(self.get_boards_cb())
        self._pdfs_cache = list(self.get_pdfs_cb())

        editor_entries = []
        for idx, editor_tab in enumerate(self._editors_cache):
            for seg in editor_tab.get_all_tagged_segments():
                entry = dict(seg)
                entry["editor_idx"] = idx
                entry["doc_title"] = editor_tab.doc_title
                editor_entries.append(entry)

        board_entries = []
        for idx, board_tab in enumerate(self._boards_cache):
            for b_item in board_tab.get_all_tagged_items():
                entry = dict(b_item)
                entry["board_idx"] = idx
                entry["board_title"] = board_tab.board_title
                board_entries.append(entry)

        pdf_entries = []
        for idx, pdf_tab in enumerate(self._pdfs_cache):
            for seg in pdf_tab.get_all_tagged_segments():
                entry = dict(seg)
                entry["pdf_idx"] = idx
                entry["doc_title"] = pdf_tab.doc_title
                pdf_entries.append(entry)
        self._pdf_entries = pdf_entries

        return editor_entries, board_entries, pdf_entries

    def refresh_view(self, target_tag=None):
        editor_items, board_items, pdf_items = self._collect_items()

        all_tags = set()
        for item in editor_items:
            all_tags.update(item["tags"])
        for item in board_items:
            all_tags.update(item["tags"])
        for item in pdf_items:
            all_tags.update(item["tags"])
        for item in self.get_inbox_cb():
            all_tags.update(item["tags"])
        all_tags.update(self.get_defined_cb())

        sorted_tags = sorted(all_tags, key=str.lower)

        self.tag_selector.blockSignals(True)
        self.tag_selector.clear()
        self.tag_selector.addItems(sorted_tags)

        if target_tag and target_tag in sorted_tags:
            self.tag_selector.setCurrentText(target_tag)
            self.current_tag = target_tag
        elif self.current_tag in sorted_tags:
            self.tag_selector.setCurrentText(self.current_tag)
        elif sorted_tags:
            self.current_tag = sorted_tags[0]
            self.tag_selector.setCurrentText(self.current_tag)
        else:
            self.current_tag = ""

        self.tag_selector.blockSignals(False)
        self._render_document(self.current_tag, editor_items, board_items, pdf_items)

    def create_tags_from_input(self):
        names = _unique_tags(self.new_tag_edit.text())
        if not names or self.add_defined_cb is None:
            return
        self.new_tag_edit.clear()
        self.add_defined_cb(names)
        self.refresh_view(names[-1])

    def edit_tag_note(self):
        if not self.current_tag or self.set_note_cb is None:
            return
        text, ok = QInputDialog.getMultiLineText(
            self, f"Anteckning om #{self.current_tag}",
            "Vad betyder taggen? (visas överst i översikten)",
            self.get_note_cb(self.current_tag)
        )
        if ok:
            self.set_note_cb(self.current_tag, text.strip())
            self.refresh_view(self.current_tag)

    def _on_tag_changed(self, tag: str):
        self.current_tag = tag
        editor_items, board_items, pdf_items = self._collect_items()
        self._render_document(tag, editor_items, board_items, pdf_items)

    def _on_filter_changed(self, index: int):
        self.source_filter = self.filter_combo.itemData(index) or "all"
        editor_items, board_items, pdf_items = self._collect_items()
        self._render_document(self.current_tag, editor_items, board_items, pdf_items)

    def _format_other_tags(self, tags: list[str], current_tag: str) -> str:
        badges = []
        for t in tags:
            if t != current_tag:
                c = get_tag_color(t).name()
                badges.append(f"<span style='color:{c}; font-weight:600;'>#{html.escape(t)}</span>")
        return " &nbsp;".join(badges)

    def _render_document(self, tag: str, editor_items: list[dict], board_items: list[dict],
                         pdf_items: list[dict] | None = None):
        pdf_items = pdf_items or []
        if not tag:
            self.browser.setHtml(
                "<p style='color:#8a92a2;'>Inga taggar hittades i projektet ännu. "
                "Skriv ett namn i fältet ovan för att skapa en tagg i förväg, eller markera text i en skrivflik "
                "eller en PDF, eller högerklicka på ett kort på en anslagstavla.</p>"
            )
            return

        tag_hex = get_tag_color(tag).name()
        matched_text = [i for i in editor_items if tag in i["tags"]] if self.source_filter in ("all", "editor") else []
        matched_board = [i for i in board_items if tag in i["tags"]] if self.source_filter in ("all", "board") else []
        matched_pdf = (
            [(n, i) for n, i in enumerate(pdf_items) if tag in i["tags"]]
            if self.source_filter in ("all", "pdf") else []
        )
        matched_inbox = (
            [i for i in self.get_inbox_cb() if tag in i["tags"]]
            if self.source_filter in ("all", "inbox") else []
        )

        html_parts = [
            f"<h1 style='color:{tag_hex}; margin-bottom:2px; font-weight:600;'>#{html.escape(tag)}</h1>",
            f"<p style='color:#8a92a2; margin-top:0; font-size:13px;'>{len(matched_text) + len(matched_board) + len(matched_pdf) + len(matched_inbox)} visade förekomster</p>",
        ]
        note = (self.get_note_cb(tag) or "").strip()
        if note:
            html_parts.append(
                "<div style='background-color:#1b2230; border-left:3px solid " + tag_hex +
                "; padding:8px 12px; margin:6px 0 4px 0; color:#cdd6e6;'>" +
                html.escape(note).replace("\n", "<br>") + "</div>"
            )
        if not (matched_text or matched_board or matched_pdf or matched_inbox) and self.source_filter == "all":
            html_parts.append(
                "<p style='color:#8a92a2; font-size:13px;'>Taggen är skapad men har inte använts än. "
                "Lägg den på markerad text, en PDF-markering eller en lapp via taggdialogen.</p>")
        html_parts.append("<hr style='border:none; border-top:1px solid #2b303a; margin:14px 0;'>")

        if self.source_filter in ("all", "editor"):
            html_parts.append("<h2 style='color:#eef1f5; font-size:16px; margin-bottom:10px;'>Textdokument</h2>")
            if not matched_text:
                html_parts.append("<p style='color:#7d8594; font-size:13px;'>Inga träffar i textdokumenten.</p>")
            else:
                for item in matched_text:
                    snippet = html.escape(item["text"])
                    context = html.escape(item["context"])
                    doc_title = html.escape(item.get("doc_title", "Dokument"))
                    pos, length = item["position"], item["length"]
                    ed_idx = item["editor_idx"]
                    other_tags = self._format_other_tags(item["tags"], tag)
                    html_parts.append(f"""
                    <div style='background-color:#1e2229; border:1px solid #2b303a; border-left:3px solid {tag_hex}; padding:12px 14px; margin-bottom:10px; border-radius:4px;'>
                        <div style='color:#8ab4f8; font-size:12px; font-weight:600;'>{doc_title}</div>
                        <div style='font-size:14px; font-weight:600; color:#ffffff; margin-top:4px;'>"{snippet}"</div>
                        <div style='color:#9aa2b2; font-size:12px; margin-top:4px;'>Stycke: <i>{context}</i></div>
                        <div style='margin-top:8px; font-size:12px;'>
                            <a href='editor:{ed_idx}:{pos}:{length}' style='color:{tag_hex}; text-decoration:none; font-weight:600;'>Gå till plats i {doc_title} →</a>
                            <span style='margin-left:14px;'>{other_tags}</span>
                        </div>
                    </div>
                    """)

        if self.source_filter in ("all", "board"):
            html_parts.append("<h2 style='color:#eef1f5; font-size:16px; margin-top:20px; margin-bottom:10px;'>Anslagstavlor</h2>")
            if not matched_board:
                html_parts.append("<p style='color:#7d8594; font-size:13px;'>Inga träffar på anslagstavlorna.</p>")
            else:
                for item in matched_board:
                    kind_label = "Bild" if item.get("kind") == "image" else "Textlapp"
                    board_title = html.escape(item.get("board_title", "Anslagstavla"))
                    note_text = html.escape(item["text"]).replace("\n", "<br>")
                    node_id = item["node_id"]
                    b_idx = item["board_idx"]
                    other_tags = self._format_other_tags(item["tags"], tag)
                    html_parts.append(f"""
                    <div style='background-color:#1e2229; border:1px solid #2b303a; border-left:3px solid {tag_hex}; padding:12px 14px; margin-bottom:10px; border-radius:4px;'>
                        <div style='color:#8ab4f8; font-size:12px; font-weight:600;'>{board_title} · {kind_label}</div>
                        <div style='color:#e2e6ed; margin-top:4px;'>{note_text}</div>
                        <div style='margin-top:8px; font-size:12px;'>
                            <a href='board:{b_idx}:{node_id}' style='color:{tag_hex}; text-decoration:none; font-weight:600;'>Visa i {board_title} →</a>
                            <span style='margin-left:14px;'>{other_tags}</span>
                        </div>
                    </div>
                    """)

        if self.source_filter in ("all", "pdf"):
            html_parts.append("<h2 style='color:#eef1f5; font-size:16px; margin-top:20px; margin-bottom:10px;'>PDF-dokument</h2>")
            if not matched_pdf:
                html_parts.append("<p style='color:#7d8594; font-size:13px;'>Inga träffar i PDF-dokumenten.</p>")
            else:
                for entry_idx, item in matched_pdf:
                    snippet = html.escape(item["text"]).replace("\n", "<br>")
                    context = html.escape(item.get("context") or "")
                    doc_title = html.escape(item.get("doc_title", "PDF"))
                    page_no = item["page"] + 1
                    other_tags = self._format_other_tags(item["tags"], tag)
                    html_parts.append(f"""
                    <div style='background-color:#1e2229; border:1px solid #2b303a; border-left:3px solid {tag_hex}; padding:12px 14px; margin-bottom:10px; border-radius:4px;'>
                        <div style='color:#8ab4f8; font-size:12px; font-weight:600;'>{doc_title} · Sida {page_no}</div>
                        <div style='font-size:14px; font-weight:600; color:#ffffff; margin-top:4px;'>"{snippet}"</div>
                        <div style='color:#9aa2b2; font-size:12px; margin-top:4px;'>Stycke: <i>{context}</i></div>
                        <div style='margin-top:8px; font-size:12px;'>
                            <a href='pdf:{entry_idx}' style='color:{tag_hex}; text-decoration:none; font-weight:600;'>Gå till sida {page_no} i {doc_title} →</a>
                            <span style='margin-left:14px;'>{other_tags}</span>
                        </div>
                    </div>
                    """)

        if self.source_filter in ("all", "inbox") and (matched_inbox or self.source_filter == "inbox"):
            html_parts.append("<h2 style='color:#eef1f5; font-size:16px; margin-top:20px; margin-bottom:10px;'>Inkorgen</h2>")
            if not matched_inbox:
                html_parts.append("<p style='color:#7d8594; font-size:13px;'>Inga träffar i inkorgen.</p>")
            for item in matched_inbox:
                body = html.escape(item["text"]).replace("\n", "<br>")
                other_tags = self._format_other_tags(item["tags"], tag)
                html_parts.append(f"""
                <div style='background-color:#1e2229; border:1px solid #2b303a; border-left:3px solid {tag_hex}; padding:12px 14px; margin-bottom:10px; border-radius:4px;'>
                    <div style='color:#8ab4f8; font-size:12px; font-weight:600;'>Inkorg · {html.escape(_inbox_time_label(item.get("created", "")))}</div>
                    <div style='color:#e2e6ed; margin-top:4px;'>{body}</div>
                    <div style='margin-top:8px; font-size:12px;'>
                        <a href='inbox:{item["id"]}' style='color:{tag_hex}; text-decoration:none; font-weight:600;'>Visa i inkorgen →</a>
                        <span style='margin-left:14px;'>{other_tags}</span>
                    </div>
                </div>
                """)

        self.browser.setHtml("".join(html_parts))

    def _on_link_clicked(self, url: QUrl):
        target = url.toString()
        if target.startswith("editor:"):
            _, ed_idx, pos, length = target.split(":")
            idx = int(ed_idx)
            if 0 <= idx < len(self._editors_cache):
                self.jumpToEditor.emit(self._editors_cache[idx], int(pos), int(length))
        elif target.startswith("board:"):
            _, b_idx, node_id = target.split(":", 2)
            idx = int(b_idx)
            if 0 <= idx < len(self._boards_cache):
                self.jumpToBoard.emit(self._boards_cache[idx], node_id)
        elif target.startswith("inbox:"):
            self.jumpToInbox.emit(target.split(":", 1)[1])
        elif target.startswith("pdf:"):
            _, entry_idx = target.split(":", 1)
            n = int(entry_idx)
            if 0 <= n < len(self._pdf_entries):
                entry = self._pdf_entries[n]
                p_idx = entry["pdf_idx"]
                if 0 <= p_idx < len(self._pdfs_cache):
                    self.jumpToPdf.emit(self._pdfs_cache[p_idx], entry["page"], entry["rects"])




# =====================================================================
# MATTE / LATEX (klipp från t.ex. Wikipedia → ekvationer)
#   1. Enkla uttryck (M_1, x^2, \alpha, \leq) blir vanlig Unicode-text (markerbar, sökbar).
#   2. Övrigt (bråk, summor, integraler, rötter) ritas som bild med matplotlibs mathtext,
#      som kan nästan allt i vanlig LaTeX-matte utan att TeX är installerat. Källan sparas.
# =====================================================================

_SUP = {**{c: s for c, s in zip("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")}, "+": "⁺", "-": "⁻", "−": "⁻", "=": "⁼", "(": "⁽", ")": "⁾",
        **{c: s for c, s in zip("abcdefghijklmnoprstuvwxyz", "ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ")}}
_SUB = {**{c: s for c, s in zip("0123456789", "₀₁₂₃₄₅₆₇₈₉")}, "+": "₊", "-": "₋", "−": "₋", "=": "₌", "(": "₍", ")": "₎",
        **{c: s for c, s in zip("aehijklmnoprstuvx", "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ")}}

_LATEX_SYMBOLS = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "varepsilon": "ε", "zeta": "ζ", "eta": "η",
    "theta": "θ", "vartheta": "ϑ", "iota": "ι", "kappa": "κ", "lambda": "λ", "mu": "μ", "nu": "ν", "xi": "ξ",
    "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "upsilon": "υ", "phi": "φ", "varphi": "φ", "chi": "χ",
    "psi": "ψ", "omega": "ω", "Gamma": "Γ", "Delta": "Δ", "Theta": "Θ", "Lambda": "Λ", "Xi": "Ξ", "Pi": "Π",
    "Sigma": "Σ", "Upsilon": "Υ", "Phi": "Φ", "Psi": "Ψ", "Omega": "Ω",
    "infty": "∞", "leq": "≤", "le": "≤", "geq": "≥", "ge": "≥", "neq": "≠", "ne": "≠", "approx": "≈", "equiv": "≡",
    "sim": "∼", "propto": "∝", "pm": "±", "mp": "∓", "times": "×", "cdot": "·", "div": "÷", "to": "→",
    "rightarrow": "→", "leftarrow": "←", "leftrightarrow": "↔", "Rightarrow": "⇒", "Leftarrow": "⇐",
    "Leftrightarrow": "⇔", "implies": "⇒", "iff": "⇔", "mapsto": "↦", "in": "∈", "notin": "∉", "subset": "⊂",
    "subseteq": "⊆", "supset": "⊃", "supseteq": "⊇", "cup": "∪", "cap": "∩", "emptyset": "∅", "varnothing": "∅",
    "forall": "∀", "exists": "∃", "neg": "¬", "land": "∧", "lor": "∨", "partial": "∂", "nabla": "∇",
    "sum": "∑", "prod": "∏", "int": "∫", "oint": "∮", "ldots": "…", "dots": "…", "cdots": "⋯", "hbar": "ħ",
    "ell": "ℓ", "degree": "°", "circ": "∘", "perp": "⊥", "parallel": "∥", "angle": "∠", "star": "⋆",
    "langle": "⟨", "rangle": "⟩", "lbrace": "{", "rbrace": "}", "colon": ":", "prime": "′",
    ",": "\u2009", ";": "\u2004", ":": "\u2005", "!": "", "quad": "\u2003", "qquad": "\u2003\u2003", " ": " ",
    "%": "%", "&": "&", "#": "#", "_": "_", "$": "$", "{": "{", "}": "}",
}
_BLACKBOARD = {"R": "ℝ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "C": "ℂ", "P": "ℙ", "H": "ℍ"}

_STYLE_RE = re.compile(r"\\(?:display|text|script|scriptscript)style\b\s*")


def _match_brace(s: str, start: int) -> int:
    """Index för den måsvinge som stänger s[start] == '{' (eller -1)."""
    depth = 0
    for i in range(start, len(s)):
        c = s[i]
        if c == "\\":
            continue
        if c == "{" and (i == 0 or s[i - 1] != "\\"):
            depth += 1
        elif c == "}" and (i == 0 or s[i - 1] != "\\"):
            depth -= 1
            if depth == 0:
                return i
    return -1


def _script_to_unicode(content: str, table: dict) -> str | None:
    out = []
    for ch in content.strip():
        if ch == " ":
            continue
        m = table.get(ch)
        if m is None:
            return None
        out.append(m)
    return "".join(out)


def latex_to_unicode(src: str) -> str | None:
    """Gör om ett enkelt LaTeX-uttryck till Unicode-text. Ger None om det är för avancerat (bråk, bilder krävs)."""
    s = _STYLE_RE.sub("", src).strip()
    if not s:
        return None
    out = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", s[i:])
            if not m:
                return None
            name = m.group(1)
            i += len(m.group(0))
            if name in ("mathbb", "mathrm", "operatorname", "text", "mathit", "mathbf", "textbf", "mathsf", "textrm"):
                while i < n and s[i] == " ":
                    i += 1
                if i < n and s[i] == "{":
                    j = _match_brace(s, i)
                    if j < 0:
                        return None
                    inner = s[i + 1:j]
                    i = j + 1
                else:
                    return None
                if name == "mathbb":
                    mapped = "".join(_BLACKBOARD.get(ch) or "" for ch in inner)
                    if len(mapped) != len(inner):
                        return None
                    out.append(mapped)
                elif re.fullmatch(r"[A-Za-z0-9 ]*", inner):
                    out.append(inner)
                else:
                    return None
            elif name == "sqrt":
                while i < n and s[i] == " ":
                    i += 1
                if i < n and s[i] == "{":
                    j = _match_brace(s, i)
                    if j < 0:
                        return None
                    inner = s[i + 1:j]
                    i = j + 1
                elif i < n and s[i].isalnum():
                    inner = s[i]
                    i += 1
                else:
                    return None
                sub = latex_to_unicode(inner)
                if sub is None:
                    return None
                out.append("√" + (sub if re.fullmatch(r"[\w.]+", sub) else f"({sub})"))
            elif name in _LATEX_SYMBOLS:
                out.append(_LATEX_SYMBOLS[name])
            else:
                return None                     # \frac, \left, \hat, \begin … kräver bildrendering
        elif c in "_^":
            table = _SUB if c == "_" else _SUP
            i += 1
            if i >= n:
                return None
            if s[i] == "{":
                j = _match_brace(s, i)
                if j < 0:
                    return None
                content = s[i + 1:j]
                i = j + 1
            elif s[i] == "\\":
                m = re.match(r"\\([A-Za-z]+)", s[i:])
                if m and m.group(1) in ("prime",):
                    content = "′"
                    i += len(m.group(0))
                    out.append(content)
                    continue
                return None
            else:
                content = s[i]
                i += 1
            mapped = _script_to_unicode(content, table)
            if mapped is None:
                return None
            out.append(mapped)
        elif c == "{":
            j = _match_brace(s, i)
            if j < 0:
                return None
            sub = latex_to_unicode(s[i + 1:j]) if s[i + 1:j].strip() else ""
            if sub is None:
                return None
            out.append(sub)
            i = j + 1
        elif c == "}":
            return None
        elif c == "'":
            out.append("′")
            i += 1
        elif c == "~":
            out.append("\u00a0")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def clean_latex(src: str) -> str:
    """Förbereder LaTeX från t.ex. Wikipedia för mathtext (tar bort stilkommandon, ersätter okända makron)."""
    s = _STYLE_RE.sub("", src).strip()
    s = re.sub(r"\\operatorname\s*\*?\s*\{([^{}]*)\}", r"\\mathrm{\1}", s)
    s = re.sub(r"\\(?:dfrac|tfrac)\b", r"\\frac", s)
    s = re.sub(r"\\boldsymbol\b", r"\\mathbf", s)
    s = re.sub(r"\\(?:bigl|biggl|Bigl|Biggl)\b", r"\\left", s)
    s = re.sub(r"\\(?:bigr|biggr|Bigr|Biggr)\b", r"\\right", s)
    s = s.replace("\\limits", "").replace("\\nolimits", "")
    s = re.sub(r"\\mathrm\s*\{\s*d\s*\}", r"\\mathrm{d}", s)
    return s


_MATH_IMAGE_CACHE: "OrderedDict[tuple, QImage]" = OrderedDict()
_MPL_STATE = {"tried": False, "fn": None}
MATH_DPI = 300


_MPL_LOCK = threading.Lock()


def _load_mathtext():
    with _MPL_LOCK:
        return _load_mathtext_locked()


def _load_mathtext_locked():
    if not _MPL_STATE["tried"]:
        _MPL_STATE["tried"] = True
        try:
            import matplotlib
            matplotlib.rcParams["mathtext.fontset"] = "stix"
            from matplotlib.figure import Figure

            def draw(markup: str, buf, size: float, dpi: int, color: str):
                fig = Figure(figsize=(0.1, 0.1), dpi=dpi)
                fig.patch.set_alpha(0.0)
                fig.text(0.0, 0.0, markup, fontsize=size, color=color)
                fig.savefig(buf, format="png", dpi=dpi, transparent=True, bbox_inches="tight", pad_inches=0.03)

            _MPL_STATE["fn"] = draw
        except Exception:
            _MPL_STATE["fn"] = None
    return _MPL_STATE["fn"]


def math_rendering_available() -> bool:
    return _load_mathtext() is not None


def normalize_math_bg(bg) -> str:
    """Bakgrundsfärg för formel som '#rrggbb', eller '' för genomskinlig."""
    if not bg or str(bg).lower() in ("transparent", "none"):
        return ""
    c = QColor(str(bg))
    return c.name().lower() if c.isValid() else ""


def math_text_color_for(bg: str) -> str:
    """Textfärg som syns mot en vald bakgrund."""
    return "#1b1d21" if QColor(bg).lightness() > 140 else "#f2f4f8"


def normalize_math_fg(fg) -> str:
    """Vald textfärg för formel: '#000000', '#ffffff' eller '' (automatisk)."""
    s = str(fg or "").lower()
    return {"#000000": "#000000", "black": "#000000", "k": "#000000",
            "#ffffff": "#ffffff", "white": "#ffffff", "w": "#ffffff"}.get(s, "")


def render_latex(src: str, color: str = "#e2e6ed", size_pt: float = 14.0, bg: str = "", fg: str = "") -> QImage | None:
    """Ritar LaTeX som bild. Utan bg är bilden genomskinlig; med bg fylls en rundad ruta bakom formeln och
    textfärgen väljs automatiskt så att den syns. devicePixelRatio är satt så att logisk storlek motsvarar size_pt.
    Ger None om uttrycket inte går att tolka (t.ex. matriser) eller om matplotlib saknas."""
    bg = normalize_math_bg(bg)
    fg = normalize_math_fg(fg)
    if bg:
        text_color = fg or math_text_color_for(bg)
        key = (src, "bg" + bg + text_color, round(size_pt, 1))
        hit = _MATH_IMAGE_CACHE.get(key)
        if hit is not None:
            _MATH_IMAGE_CACHE.move_to_end(key)
            return hit
        base = render_latex(src, text_color, size_pt)
        if base is None:
            return None
        dpr = base.devicePixelRatio() or 1.0
        pad = int(round(5 * dpr))
        out = QImage(base.width() + 2 * pad, base.height() + 2 * pad, QImage.Format.Format_ARGB32_Premultiplied)
        out.fill(Qt.GlobalColor.transparent)
        painter = QPainter(out)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setBrush(QBrush(QColor(bg)))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(QRectF(out.rect()), 4 * dpr, 4 * dpr)
        painter.drawImage(QRectF(pad, pad, base.width(), base.height()), base)
        painter.end()
        out.setDevicePixelRatio(dpr)
        _MATH_IMAGE_CACHE[key] = out
        while len(_MATH_IMAGE_CACHE) > 80:
            _MATH_IMAGE_CACHE.popitem(last=False)
        return out
    color = fg or color
    key = (src, color, round(size_pt, 1))
    hit = _MATH_IMAGE_CACHE.get(key)
    if hit is not None:
        _MATH_IMAGE_CACHE.move_to_end(key)
        return hit
    fn = _load_mathtext()
    if fn is None:
        return None
    body = clean_latex(src)
    if not body:
        return None
    try:
        buf = io.BytesIO()
        fn(f"${body}$", buf, size_pt, MATH_DPI, color)
        img = QImage.fromData(buf.getvalue(), "PNG")
    except Exception:
        return None
    if img.isNull():
        return None
    img.setDevicePixelRatio(MATH_DPI / 96.0)
    _MATH_IMAGE_CACHE[key] = img
    while len(_MATH_IMAGE_CACHE) > 80:
        _MATH_IMAGE_CACHE.popitem(last=False)
    return img


def render_text_image(text: str, color: str = "#e2e6ed", size_pt: float = 18.0, bg: str = "", fg: str = "") -> QImage | None:
    """Ritar fri text som bild i samma skala och med samma bakgrund/textfärg-regler som formler
    (genomskinlig eller rundad bakgrund; textfärg automatisk/svart/vit). Ger None för tom text."""
    if not text or not text.strip():
        return None
    bg = normalize_math_bg(bg)
    fg = normalize_math_fg(fg)
    text_color = fg or (math_text_color_for(bg) if bg else color)
    dpr = MATH_DPI / 96.0
    font = QFont(QFont().family())
    font.setPixelSize(max(2, int(round(size_pt * MATH_DPI / 72.0))))
    doc = QTextDocument()
    doc.setDocumentMargin(0)
    doc.setDefaultFont(font)
    doc.setPlainText(text.rstrip("\n"))
    cur = QTextCursor(doc)
    cur.select(QTextCursor.SelectionType.Document)
    fmt = QTextCharFormat()
    fmt.setForeground(QColor(text_color))
    cur.mergeCharFormat(fmt)
    w = max(1, int(math.ceil(doc.idealWidth())))
    h = max(1, int(math.ceil(doc.size().height())))
    pad = int(round((7 if bg else 3) * dpr))
    out = QImage(w + 2 * pad, h + 2 * pad, QImage.Format.Format_ARGB32_Premultiplied)
    out.fill(Qt.GlobalColor.transparent)
    painter = QPainter(out)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setRenderHint(QPainter.RenderHint.TextAntialiasing)
    if bg:
        painter.setBrush(QBrush(QColor(bg)))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(QRectF(out.rect()), 4 * dpr, 4 * dpr)
    painter.translate(pad, pad)
    doc.drawContents(painter)
    painter.end()
    out.setDevicePixelRatio(dpr)
    return out


def math_image_logical_size(img: QImage) -> tuple[float, float]:
    dpr = img.devicePixelRatio() or 1.0
    return img.width() / dpr, img.height() / dpr


_DISPLAY_WRAPPER_RE = re.compile(r"\{\s*\\(?:display|text|script|scriptscript)style\b")


def find_math_spans(text: str) -> list[tuple[int, int, str, bool]]:
    """Hittar matte i text: $…$, $$…$$, \\(…\\), \\[…\\] och Wikipedias {\\displaystyle …}.
    Returnerar (start, slut, latex, fristående) i ordning."""
    spans: list[tuple[int, int, str, bool]] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "{":
            m = _DISPLAY_WRAPPER_RE.match(text, i)
            if m:
                j = _match_brace(text, i)
                if j > 0:
                    spans.append((i, j + 1, text[m.end():j].strip(), False))
                    i = j + 1
                    continue
        elif c == "\\" and i + 1 < n and text[i + 1] in "([":
            closer = "\\)" if text[i + 1] == "(" else "\\]"
            j = text.find(closer, i + 2)
            if j > 0 and text[i + 2:j].strip():
                spans.append((i, j + 2, text[i + 2:j].strip(), text[i + 1] == "["))
                i = j + 2
                continue
        elif c == "\\" and i + 1 < n:
            i += 2                       # \$ och andra escapes
            continue
        elif c == "$":
            if text.startswith("$$", i):
                j = text.find("$$", i + 2)
                if j > 0 and text[i + 2:j].strip():
                    spans.append((i, j + 2, text[i + 2:j].strip(), True))
                    i = j + 2
                    continue
            else:
                j = i + 1
                while j < n and text[j] != "$" and text[j] != "\n":
                    if text[j] == "\\":
                        j += 1
                    j += 1
                if (j < n and text[j] == "$" and j > i + 1 and not text[i + 1].isspace()
                        and not text[j - 1].isspace() and not (j + 1 < n and text[j + 1].isdigit())):
                    spans.append((i, j + 1, text[i + 1:j].strip(), False))
                    i = j + 1
                    continue
        i += 1
    return spans


def split_math_text(text: str) -> list[tuple[str, str, bool]]:
    """Delar upp text i ('text', sträng, False) och ('math', latex, fristående)."""
    parts: list[tuple[str, str, bool]] = []
    pos = 0
    for a, b, latex, disp in find_math_spans(text):
        if a > pos:
            parts.append(("text", text[pos:a], False))
        parts.append(("math", latex, disp))
        pos = b
    if pos < len(text):
        parts.append(("text", text[pos:], False))
    return parts


def simplify_math_in_text(text: str) -> str:
    """För ren text (anteckningslappar): enkla matteuttryck blir Unicode, {\\displaystyle …}-skalet försvinner.
    Avancerade uttryck lämnas som LaTeX-källa (utan Wikipedias omslag)."""
    out = []
    for kind, val, disp in split_math_text(text):
        if kind == "text":
            out.append(val)
        else:
            simple = latex_to_unicode(val)
            out.append(simple if simple is not None else f"${val}$")
    return "".join(out)


def math_resource_name(latex: str, bg: str = "", fg: str = "") -> str:
    """Bildnamn i textdokument som bär källkoden (så att formeln kan redigeras och ritas om).
    Valfria delar efter källkoden: bakgrund som sex hexsiffror, textfärg som k (svart) eller w (vit)."""
    name = "math_" + latex.encode("utf-8").hex()
    bg = normalize_math_bg(bg)
    fg = normalize_math_fg(fg)
    if bg:
        name += "_" + bg[1:]
    if fg:
        name += "_" + ("k" if fg == "#000000" else "w")
    return name


def _split_math_name(name: str) -> tuple[str | None, str, str]:
    if not name or not name.startswith("math_"):
        return None, "", ""
    body, *rest = name[5:].split("_")
    try:
        src = bytes.fromhex(body).decode("utf-8")
    except Exception:
        return None, "", ""
    bg = fg = ""
    for seg in rest:
        if seg in ("k", "w"):
            fg = normalize_math_fg(seg)
        elif len(seg) == 6:
            bg = normalize_math_bg("#" + seg)
    return src, bg, fg


def math_source_from_name(name: str) -> str | None:
    return _split_math_name(name)[0]


def math_bg_from_name(name: str) -> str:
    return _split_math_name(name)[1]


def math_fg_from_name(name: str) -> str:
    return _split_math_name(name)[2]


_LAST_FORMULA_BG = [""]          # senast valda bakgrund (gäller nya formler under sessionen)
_LAST_FORMULA_FG = [""]          # senast vald textfärg ('' = automatisk)


class FormulaDialog(QDialog):
    """Skriv eller klistra in LaTeX och se resultatet direkt."""

    BG_PRESETS = (("Genomskinlig", ""), ("Vit", "#ffffff"), ("Ljusgul", "#f3e3a0"), ("Mörkgrå", "#2b303a"), ("Svart", "#000000"))

    FG_CHOICES = (("Automatisk", ""), ("Svart", "#000000"), ("Vit", "#ffffff"))

    def __init__(self, parent, latex: str = "", dark: bool = True, title: str = "Formel", bg: str | None = None,
                 fg: str | None = None):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.setMinimumWidth(520)
        self._dark = dark
        lay = QVBoxLayout(self)
        lay.addWidget(QLabel("LaTeX (t.ex. från Wikipedia – {\\displaystyle …} och $…$ klarar sig):"))
        self.edit = QTextEdit()
        self.edit.setAcceptRichText(False)
        self.edit.setFixedHeight(84)
        self.edit.setFont(QFont("Consolas", 11))
        self.edit.setPlainText(latex)
        lay.addWidget(self.edit)
        bg_row = QHBoxLayout()
        bg_row.addWidget(QLabel("Bakgrund:"))
        self.bg_combo = QComboBox()
        for label, hx in self.BG_PRESETS:
            self.bg_combo.addItem(self._bg_icon(hx), label, hx)
        self.bg_combo.addItem("Egen färg…", None)
        self._bg_prev = 0
        self.set_bg(_LAST_FORMULA_BG[0] if bg is None else normalize_math_bg(bg))
        self.bg_combo.currentIndexChanged.connect(self._bg_changed)
        bg_row.addWidget(self.bg_combo)
        bg_row.addSpacing(16)
        bg_row.addWidget(QLabel("Textfärg:"))
        self.fg_combo = QComboBox()
        for label, hx in self.FG_CHOICES:
            self.fg_combo.addItem(label, hx)
        want_fg = _LAST_FORMULA_FG[0] if fg is None else normalize_math_fg(fg)
        self.fg_combo.setCurrentIndex(max(0, self.fg_combo.findData(want_fg)))
        self.fg_combo.currentIndexChanged.connect(lambda _i: self._update_preview())
        bg_row.addWidget(self.fg_combo)
        bg_row.addStretch(1)
        lay.addLayout(bg_row)
        self.preview = QLabel()
        self.preview.setMinimumHeight(90)
        self.preview.setAlignment(Qt.AlignmentFlag.AlignCenter)
        bg, border = ("#181b20", "#2b303a") if dark else ("#faf8f4", "#d4cfc5")
        self.preview.setStyleSheet(f"background-color:{bg}; border:1px solid {border}; border-radius:4px; padding:8px;")
        lay.addWidget(self.preview)
        self.status = QLabel("")
        self.status.setWordWrap(True)
        self.status.setStyleSheet("color:#c97b7b; font-size:11px; background: transparent;")
        lay.addWidget(self.status)
        buttons = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        lay.addWidget(buttons)
        self._timer = QTimer(self)
        self._timer.setSingleShot(True)
        self._timer.setInterval(180)
        self._timer.timeout.connect(self._update_preview)
        self.edit.textChanged.connect(self._timer.start)
        self._update_preview()

    @staticmethod
    def _bg_icon(hx: str) -> QIcon:
        pm = QPixmap(16, 16)
        pm.fill(QColor(hx) if hx else QColor("#3a4150"))
        painter = QPainter(pm)
        if not hx:                                          # genomskinlig: diagonal linje
            painter.setPen(QPen(QColor("#9aa3b2"), 1.5))
            painter.drawLine(2, 14, 14, 2)
        painter.setPen(QPen(QColor("#6b7384"), 1))
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawRect(0, 0, 15, 15)
        painter.end()
        return QIcon(pm)

    def bg(self) -> str:
        return normalize_math_bg(self.bg_combo.currentData() or "")

    def fg(self) -> str:
        return normalize_math_fg(self.fg_combo.currentData() or "")

    def set_fg(self, fg: str):
        self.fg_combo.setCurrentIndex(max(0, self.fg_combo.findData(normalize_math_fg(fg))))

    def set_bg(self, bg: str):
        bg = normalize_math_bg(bg)
        for i in range(self.bg_combo.count()):
            d = self.bg_combo.itemData(i)
            if d is not None and normalize_math_bg(d) == bg and (bg or d == ""):
                self.bg_combo.setCurrentIndex(i)
                self._bg_prev = i
                return
        self._set_custom_bg(bg)

    def _set_custom_bg(self, bg: str):
        last = self.bg_combo.count() - 1                    # "Egen färg…" är alltid sist
        if last >= 1 and self.bg_combo.itemData(last - 1, Qt.ItemDataRole.UserRole + 1) == "custom":
            self.bg_combo.removeItem(last - 1)
            last -= 1
        self.bg_combo.insertItem(last, self._bg_icon(bg), f"Egen: {bg}", bg)
        self.bg_combo.setItemData(last, "custom", Qt.ItemDataRole.UserRole + 1)
        self.bg_combo.setCurrentIndex(last)
        self._bg_prev = last

    def _bg_changed(self, idx: int):
        if self.bg_combo.itemData(idx) is None:             # "Egen färg…"
            start = QColor(self.bg() or "#ffffff")
            col = QColorDialog.getColor(start, self, "Bakgrundsfärg för formeln")
            self.bg_combo.blockSignals(True)
            if col.isValid():
                self._set_custom_bg(col.name())
            else:
                self.bg_combo.setCurrentIndex(self._bg_prev)
            self.bg_combo.blockSignals(False)
        else:
            self._bg_prev = idx
        self._update_preview()

    def latex(self) -> str:
        raw = self.edit.toPlainText().strip()
        spans = find_math_spans(raw)
        if len(spans) == 1 and spans[0][0] == 0 and spans[0][1] == len(raw):
            return spans[0][2]          # utan omslag ($…$, {\displaystyle …})
        return raw

    def _update_preview(self):
        src = self.latex()
        if not src:
            self.preview.clear()
            self.status.setText("")
            return
        if not math_rendering_available():
            self.status.setText("Formelritning kräver matplotlib (pip install matplotlib).")
            self.preview.clear()
            return
        img = render_latex(src, "#e2e6ed" if self._dark else "#1b1d21", 18, self.bg(), self.fg())
        if img is None:
            self.preview.clear()
            self.status.setText("Kan inte tolka formeln. Matriser och vissa LaTeX-miljöer (align, pmatrix) stöds inte.")
        else:
            self.status.setText("")
            self.preview.setPixmap(QPixmap.fromImage(img))

    @staticmethod
    def get_full(parent, latex: str = "", bg: str | None = None, fg: str | None = None, dark: bool = True,
                 title: str = "Formel") -> tuple[str, str, str] | None:
        """Returnerar (latex, bakgrund, textfärg) eller None. bg/fg=None betyder 'senast valda'."""
        dlg = FormulaDialog(parent, latex, dark, title, bg, fg)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return None
        s = dlg.latex()
        if not s:
            return None
        _LAST_FORMULA_BG[0] = dlg.bg()
        _LAST_FORMULA_FG[0] = dlg.fg()
        return s, dlg.bg(), dlg.fg()

    @staticmethod
    def get_with_bg(parent, latex: str = "", bg: str | None = None, dark: bool = True,
                    title: str = "Formel") -> tuple[str, str] | None:
        res = FormulaDialog.get_full(parent, latex, bg, None, dark, title)
        return (res[0], res[1]) if res else None

    @staticmethod
    def get(parent, latex: str = "", dark: bool = True, title: str = "Formel") -> str | None:
        res = FormulaDialog.get_with_bg(parent, latex, None, dark, title)
        return res[0] if res else None



# ======================= Bild till LaTeX (pix2tex) =======================
PIX2TEX_SCRIPT = r"""
import sys, json
try:
    from PIL import Image
    from pix2tex.cli import LatexOCR
except Exception as e:
    print(json.dumps({"error": "pix2tex kunde inte laddas: " + str(e)})); sys.exit(0)
try:
    m = LatexOCR()
    print(json.dumps({"latex": m(Image.open(sys.argv[1]))}))
except Exception as e:
    print(json.dumps({"error": str(e)}))
"""


def _python_candidates() -> list[str]:
    s = QSettings("CompleteWriterPro", "CompleteWriterPro").value("latexocr/python", "", type=str)
    cands = [os.environ.get("CWP_LATEXOCR_PYTHON", ""), s]
    if not getattr(sys, "frozen", False):
        cands.append(sys.executable)
    for n in ("python", "python3", "py"):
        cands.append(shutil.which(n) or "")
    seen, out = set(), []
    for c in cands:
        if c and c not in seen and os.path.exists(c):
            seen.add(c)
            out.append(c)
    return out


def _run_quiet(cmd: list[str], timeout: int, input_: bytes | None = None):
    kw = {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0)} if os.name == "nt" else {}
    return subprocess.run(cmd, input=input_, capture_output=True, timeout=timeout, **kw)


def find_pix2tex_python() -> str | None:
    """Första Python-tolken som har pix2tex installerat (annars None)."""
    for c in _python_candidates():
        try:
            if _run_quiet([c, "-c", "import pix2tex"], 120).returncode == 0:
                return c
        except Exception:
            continue
    return None


class LatexOcrWorker(QThread):
    """mode 'ocr': läser formeln i bilden. mode 'install': kör pip install pix2tex. done(latex, fel)."""
    done = pyqtSignal(str, str)

    def __init__(self, mode: str, image_path: str = "", parent=None):
        super().__init__(parent)
        self.mode = mode
        self.image_path = image_path

    def run(self):
        try:
            if self.mode == "install":
                cands = _python_candidates()
                if not cands:
                    self.done.emit("", "Hittar ingen Python. Installera Python (python.org, med 'Add to PATH') och försök igen.")
                    return
                r = _run_quiet([cands[0], "-m", "pip", "install", "pix2tex"], 3600)
                if r.returncode != 0:
                    tail = (r.stderr or b"").decode("utf-8", "replace").strip().splitlines()[-3:]
                    self.done.emit("", "pip misslyckades: " + " ".join(tail))
                else:
                    self.done.emit("ok", "")
                return
            py = find_pix2tex_python()
            if py is None:
                self.done.emit("", "NOPIX2TEX")
                return
            r = _run_quiet([py, "-c", PIX2TEX_SCRIPT, self.image_path], 900)
            lines = (r.stdout or b"").decode("utf-8", "replace").strip().splitlines()
            data = json.loads(lines[-1]) if lines else {}
            if "latex" in data:
                self.done.emit(data["latex"], "")
            else:
                self.done.emit("", data.get("error") or (r.stderr or b"").decode("utf-8", "replace").strip()[-300:] or "Okänt fel")
        except Exception as e:
            self.done.emit("", str(e) or "Okänt fel")


class SnipOverlay(QWidget):
    """Mörkt helskärmslager där man drar upp ett område; resultatet skickas som QPixmap."""
    picked = pyqtSignal(object)
    cancelled = pyqtSignal()

    def __init__(self, shot: QPixmap):
        super().__init__(None, Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.Tool)
        self.shot = shot
        self.a = self.b = None
        self.setCursor(Qt.CursorShape.CrossCursor)
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)

    def sel(self) -> QRectF | None:
        if self.a is None or self.b is None:
            return None
        return QRectF(self.a, self.b).normalized()

    def paintEvent(self, _e):
        p = QPainter(self)
        p.drawPixmap(self.rect(), self.shot)
        p.fillRect(self.rect(), QColor(0, 0, 0, 110))
        r = self.sel()
        if r is not None and r.width() > 1 and r.height() > 1:
            p.drawPixmap(r.toRect(), self.shot, self._src(r))
            p.setPen(QPen(QColor("#4c9bd6"), 2))
            p.drawRect(r)
        p.setPen(QColor("#ffffff"))
        p.drawText(20, 30, "Dra över formeln för att ta ett skärmklipp – Esc avbryter")

    def _src(self, r: QRectF) -> QRectF:
        k = self.shot.width() / max(1, self.width())
        return QRectF(r.x() * k, r.y() * k, r.width() * k, r.height() * k)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.a = self.b = e.position()
            self.update()

    def mouseMoveEvent(self, e):
        if self.a is not None and e.buttons() & Qt.MouseButton.LeftButton:
            self.b = e.position()
            self.update()

    def mouseReleaseEvent(self, e):
        if e.button() != Qt.MouseButton.LeftButton or self.a is None:
            return
        self.b = e.position()
        r = self.sel()
        self.close()
        if r is None or r.width() < 6 or r.height() < 6:
            self.cancelled.emit()
        else:
            self.picked.emit(self.shot.copy(self._src(r).toRect()))

    def keyPressEvent(self, e):
        if e.key() == Qt.Key.Key_Escape:
            self.close()
            self.cancelled.emit()


class FormulaImageDialog(QDialog):
    """Klistra in eller klipp ut en bild på en formel → LaTeX-kod (pix2tex körs lokalt, utan internet efter första gången)."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Bild till LaTeX")
        self.setMinimumWidth(620)
        self.use_latex: str | None = None
        self._worker = None
        self._snip = None
        self._pix: QPixmap | None = None
        lay = QVBoxLayout(self)
        row = QHBoxLayout()
        self.btn_paste = QPushButton("Klistra in bild (Ctrl+V)")
        self.btn_snip = QPushButton("Ta skärmklipp")
        self.btn_open = QPushButton("Öppna bildfil…")
        for b in (self.btn_paste, self.btn_snip, self.btn_open):
            row.addWidget(b)
        row.addStretch(1)
        lay.addLayout(row)
        self.img_label = QLabel("Klistra in en bild på en formel (t.ex. efter Win+Shift+S), eller ta ett skärmklipp här.")
        self.img_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.img_label.setMinimumHeight(110)
        self.img_label.setStyleSheet("border:1px dashed #4a5262; border-radius:4px; padding:8px;")
        lay.addWidget(self.img_label)
        self.status = QLabel("")
        self.status.setWordWrap(True)
        lay.addWidget(self.status)
        self.btn_install = QPushButton("Installera pix2tex…")
        self.btn_install.setVisible(False)
        lay.addWidget(self.btn_install)
        lay.addWidget(QLabel("LaTeX (kontrollera och rätta vid behov):"))
        self.edit = QTextEdit()
        self.edit.setAcceptRichText(False)
        self.edit.setFixedHeight(84)
        self.edit.setFont(QFont("Consolas", 11))
        lay.addWidget(self.edit)
        self.preview = QLabel()
        self.preview.setMinimumHeight(70)
        self.preview.setAlignment(Qt.AlignmentFlag.AlignCenter)
        lay.addWidget(self.preview)
        row2 = QHBoxLayout()
        self.btn_copy = QPushButton("Kopiera LaTeX")
        self.btn_use = QPushButton("Använd som formel…")
        self.btn_use.setToolTip("Öppnar formeldialogen i den aktiva texten eller tavlan, med koden ifylld")
        self.btn_close = QPushButton("Stäng")
        row2.addStretch(1)
        for b in (self.btn_copy, self.btn_use, self.btn_close):
            row2.addWidget(b)
        lay.addLayout(row2)
        self.btn_paste.clicked.connect(self.paste_image)
        self.btn_snip.clicked.connect(self.start_snip)
        self.btn_open.clicked.connect(self.open_file)
        self.btn_install.clicked.connect(self.install)
        self.btn_copy.clicked.connect(lambda: QApplication.clipboard().setText(self.edit.toPlainText().strip()))
        self.btn_use.clicked.connect(self._use)
        self.btn_close.clicked.connect(self.reject)
        QShortcut(QKeySequence("Ctrl+V"), self, activated=self.paste_image)
        self._timer = QTimer(self)
        self._timer.setSingleShot(True)
        self._timer.setInterval(250)
        self._timer.timeout.connect(self._update_preview)
        self.edit.textChanged.connect(self._timer.start)
        self.edit.textChanged.connect(self._update_buttons)
        self._update_buttons()

    # ----- bild in -----
    def paste_image(self):
        img = QApplication.clipboard().image()
        if img.isNull():
            self.status.setText("Urklippet innehåller ingen bild. Ta ett skärmklipp (Win+Shift+S) och försök igen.")
            return
        self.set_pixmap(QPixmap.fromImage(img))

    def open_file(self):
        path, _ = QFileDialog.getOpenFileName(self, "Välj bild på formel", "", "Bilder (*.png *.jpg *.jpeg *.bmp *.gif *.webp)")
        if path:
            pm = QPixmap(path)
            if pm.isNull():
                self.status.setText("Bilden kunde inte öppnas.")
            else:
                self.set_pixmap(pm)

    def start_snip(self):
        main = self.parent().window() if self.parent() is not None else None
        wins = [w for w in (main, self) if w is not None and w.isVisible()]
        for w in wins:
            w.hide()
        QTimer.singleShot(300, lambda: self._do_snip(wins))

    def _do_snip(self, wins):
        screen = QApplication.screenAt(QCursor.pos()) or QApplication.primaryScreen()
        shot = screen.grabWindow(0)
        self._snip = SnipOverlay(shot)
        self._snip.setGeometry(screen.geometry())
        self._snip.picked.connect(lambda pm: self._snip_done(wins, pm))
        self._snip.cancelled.connect(lambda: self._snip_done(wins, None))
        self._snip.show()
        self._snip.activateWindow()
        self._snip.setFocus()

    def _snip_done(self, wins, pm):
        for w in wins:
            w.show()
        self.raise_()
        self.activateWindow()
        if pm is not None:
            self.set_pixmap(pm)

    def set_pixmap(self, pm: QPixmap):
        self._pix = pm
        self.img_label.setPixmap(pm.scaled(560, 150, Qt.AspectRatioMode.KeepAspectRatio,
                                           Qt.TransformationMode.SmoothTransformation))
        self.run_ocr()

    # ----- OCR -----
    def run_ocr(self):
        if self._pix is None or (self._worker is not None and self._worker.isRunning()):
            return
        fd, path = tempfile.mkstemp(prefix="cwp_formel_", suffix=".png")
        os.close(fd)
        pm = self._pix
        if pm.width() < 400 and pm.height() < 400:          # små klipp läses bättre uppskalade
            pm = pm.scaled(pm.width() * 2, pm.height() * 2, Qt.AspectRatioMode.KeepAspectRatio,
                           Qt.TransformationMode.SmoothTransformation)
        pm.save(path, "PNG")
        self._tmp_img = path
        self.status.setText("Läser formeln … (första gången hämtas modellen, ca 100 MB, och det kan ta en stund)")
        self.btn_install.setVisible(False)
        self._busy(True)
        self._worker = LatexOcrWorker("ocr", path, self)
        self._worker.done.connect(self._ocr_done)
        self._worker.start()

    def _ocr_done(self, latex: str, err: str):
        self._busy(False)
        try:
            os.remove(self._tmp_img)
        except OSError:
            pass
        if err == "NOPIX2TEX":
            self.status.setText("pix2tex är inte installerat (krävs en gång, ca 1–2 GB inkl. PyTorch).")
            self.btn_install.setVisible(True)
        elif err:
            self.status.setText("Misslyckades: " + err)
        else:
            self.status.setText("Klart. Kontrollera koden mot bilden – små fel är vanliga.")
            self.edit.setPlainText(latex.strip())

    def install(self):
        if QMessageBox.question(self, "Installera pix2tex",
                                "Detta kör 'pip install pix2tex' i din Python-installation och hämtar PyTorch "
                                "(1–2 GB). Det kan ta flera minuter. Fortsätta?") != QMessageBox.StandardButton.Yes:
            return
        self.status.setText("Installerar pix2tex … vänta, fönstret kan ligga stilla en stund.")
        self.btn_install.setVisible(False)
        self._busy(True)
        self._worker = LatexOcrWorker("install", "", self)
        self._worker.done.connect(self._install_done)
        self._worker.start()

    def _install_done(self, ok: str, err: str):
        self._busy(False)
        if err:
            self.status.setText("Installationen misslyckades: " + err)
            self.btn_install.setVisible(True)
        else:
            self.status.setText("Installerat. Klistra in bilden igen.")
            if self._pix is not None:
                self.run_ocr()

    def _busy(self, on: bool):
        for b in (self.btn_paste, self.btn_snip, self.btn_open):
            b.setEnabled(not on)

    # ----- resultat -----
    def latex(self) -> str:
        return self.edit.toPlainText().strip()

    def _update_buttons(self):
        has = bool(self.latex())
        self.btn_copy.setEnabled(has)
        self.btn_use.setEnabled(has)

    def _update_preview(self):
        self._update_buttons()
        s = self.latex()
        if not s:
            self.preview.clear()
            return
        img = render_latex(s, "#e2e6ed", 16.0)
        if img is None:
            self.preview.setText("(går inte att rita – kontrollera koden)")
        else:
            self.preview.setPixmap(QPixmap.fromImage(img))

    def _use(self):
        self.use_latex = self.latex()
        self.accept()

    def done_dialog(self):
        if self._worker is not None and self._worker.isRunning():
            self._worker.wait(2000)

    def reject(self):
        self.done_dialog()
        super().reject()



class TimelineDialog(FormulaDialog):
    """Antal ticks, bakgrund och textfärg för en tidslinje (samma val som för formler)."""

    def __init__(self, parent, count: int = 5, bg=None, fg=None, edit: bool = False, vertical: bool = False):
        super().__init__(parent, "", True, "Redigera tidslinje" if edit else "Ny tidslinje", bg, fg)
        lay = self.layout()
        lay.itemAt(0).widget().setText("Antal ticks (varje tick får en egen textruta, t.ex. för årtal):")
        self.edit.hide()
        self.spin = QSpinBox()
        self.spin.setRange(1, 60)
        self.spin.setValue(int(count))
        lay.insertWidget(1, self.spin)
        dir_row = QHBoxLayout()
        dir_row.addWidget(QLabel("Riktning:"))
        self.dir_combo = QComboBox()
        self.dir_combo.addItem("Vågrät", False)
        self.dir_combo.addItem("Lodrät", True)
        self.dir_combo.setCurrentIndex(1 if vertical else 0)
        dir_row.addWidget(self.dir_combo)
        dir_row.addStretch(1)
        lay.insertLayout(2, dir_row)
        self._update_preview()

    def count(self) -> int:
        return int(self.spin.value())

    def vertical(self) -> bool:
        return bool(self.dir_combo.currentData())

    def _update_preview(self):
        img = render_text_image("1969", "#e2e6ed", 18, self.bg(), self.fg())
        self.status.setText("")
        if img is None:
            self.preview.clear()
        else:
            self.preview.setPixmap(QPixmap.fromImage(img))

    @staticmethod
    def get_full(parent, count: int = 5, bg=None, fg=None, edit: bool = False, vertical: bool = False):
        dlg = TimelineDialog(parent, count, bg, fg, edit, vertical)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return None
        _LAST_FORMULA_BG[0] = dlg.bg()
        _LAST_FORMULA_FG[0] = dlg.fg()
        return dlg.count(), dlg.bg(), dlg.fg(), dlg.vertical()


class TextCardDialog(FormulaDialog):
    """Samma dialog som för formler (bakgrund, textfärg, förhandsvisning) men för vanlig text."""

    def __init__(self, parent, text: str = "", dark: bool = True, title: str = "Text", bg=None, fg=None):
        super().__init__(parent, text, dark, title, bg, fg)
        self.layout().itemAt(0).widget().setText("Text (Enter ger ny rad):")
        self.edit.setFont(QFont())
        self.edit.setFixedHeight(110)
        self.edit.setPlaceholderText("Skriv texten här...")
        self._update_preview()

    def latex(self) -> str:                      # här är "källan" vanlig text
        return self.edit.toPlainText().strip("\n").rstrip()

    def _update_preview(self):
        src = self.latex()
        if not src.strip():
            self.preview.clear()
            self.status.setText("")
            return
        img = render_text_image(src, "#e2e6ed" if self._dark else "#1b1d21", 18, self.bg(), self.fg())
        self.status.setText("")
        if img is None:
            self.preview.clear()
        else:
            self.preview.setPixmap(QPixmap.fromImage(img))

    @staticmethod
    def get_full(parent, text: str = "", bg=None, fg=None, dark: bool = True, title: str = "Text"):
        dlg = TextCardDialog(parent, text, dark, title, bg, fg)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return None
        s = dlg.latex()
        if not s.strip():
            return None
        _LAST_FORMULA_BG[0] = dlg.bg()
        _LAST_FORMULA_FG[0] = dlg.fg()
        return s, dlg.bg(), dlg.fg()


# =====================================================================
# INKORG (chattlik panel för snabba anteckningar som sorteras senare)
# =====================================================================

def _qimage_png_bytes(img: QImage) -> bytes:
    buf = QBuffer()
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    img.save(buf, "PNG")
    return bytes(buf.data())


def _inbox_time_label(iso: str) -> str:
    try:
        t = time.strptime(iso, "%Y-%m-%dT%H:%M:%S")
    except Exception:
        return iso or ""
    today = time.localtime()
    hhmm = time.strftime("%H:%M", t)
    if (t.tm_year, t.tm_yday) == (today.tm_year, today.tm_yday):
        return f"idag {hhmm}"
    return time.strftime("%Y-%m-%d ", t) + hhmm


class InboxInput(QTextEdit):
    """Inmatningsfältet längst ned: Enter skickar, Skift+Enter ger ny rad. Text klistras alltid in
    oformaterad; bilder (urklipp eller filer) läggs som förhandsvisning och skickas med nästa inlägg."""
    submitted = pyqtSignal()
    imagePasted = pyqtSignal(object)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAcceptRichText(False)
        self.setPlaceholderText("Skriv en idé, fråga eller citat…\nEnter = lägg till · Skift+Enter = ny rad\n"
                                "Ctrl+V = klistra in text eller bild")
        self.setFixedHeight(92)

    def keyPressEvent(self, e):
        if e.key() in (Qt.Key.Key_Return, Qt.Key.Key_Enter) and not (e.modifiers() & Qt.KeyboardModifier.ShiftModifier):
            self.submitted.emit()
            return
        super().keyPressEvent(e)

    def canInsertFromMimeData(self, source):
        return source.hasImage() or source.hasText() or source.hasUrls() or super().canInsertFromMimeData(source)

    def insertFromMimeData(self, source):
        taken = False
        if source.hasUrls():
            for u in source.urls():
                if u.isLocalFile() and u.toLocalFile().lower().endswith(IMAGE_EXTS):
                    img = load_image_file(u.toLocalFile())
                    if img is not None and not img.isNull():
                        self.imagePasted.emit(img)
                        taken = True
        if taken:
            return
        if source.hasText() and source.text():
            self.insertPlainText(source.text())
            return
        if source.hasImage():
            img = source.imageData()
            if isinstance(img, QPixmap):
                img = img.toImage()
            if isinstance(img, QImage) and not img.isNull():
                self.imagePasted.emit(img)


class InboxBody(QTextBrowser):
    """Själva inlägget: markerbar text (och ev. bild) med egen högerklicksmeny."""
    menuRequested = pyqtSignal(str, object)       # markerad text, global position

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setOpenLinks(False)
        self.setOpenExternalLinks(False)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setStyleSheet("QTextBrowser { background: transparent; border: none; color: #e2e6ed; font-size: 13px; }")
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.customContextMenuRequested.connect(self._ctx)
        self._last_w = -1
        self._img: QImage | None = None

    def _ctx(self, pos):
        sel = self.textCursor().selectedText().replace("\u2029", "\n").strip()
        self.menuRequested.emit(sel, self.mapToGlobal(pos))

    def set_content(self, text: str, img: QImage | None):
        self._img = img
        self._render()

    def _render(self):
        parts = []
        doc = self.document()
        avail_w = max(120, self.viewport().width() - 14)
        n_math = 0
        for kind, val, disp in split_math_text(self._text_cache_text()):
            if kind == "text":
                parts.append(html.escape(val).replace("\n", "<br>"))
                continue
            simple = latex_to_unicode(val)
            if simple is not None:
                parts.append(html.escape(simple))
                continue
            mimg = render_latex(val, "#e2e6ed", 14)
            if mimg is None:
                parts.append(html.escape("$" + val + "$"))
                continue
            name = f"inboxmath{n_math}"
            n_math += 1
            doc.addResource(QTextDocument.ResourceType.ImageResource, QUrl(name), mimg)
            mw, mh = math_image_logical_size(mimg)
            if mw > avail_w:
                mh, mw = mh * avail_w / mw, float(avail_w)
            tag = f"<img src='{name}' width='{mw:.0f}' height='{mh:.0f}' style='vertical-align:middle;'>"
            parts.append(f"<div align='center'>{tag}</div>" if disp else tag)
        if self._img is not None and not self._img.isNull():
            avail = max(120, self.viewport().width() - 14)
            w = min(self._img.width(), avail, 520)
            doc.addResource(QTextDocument.ResourceType.ImageResource, QUrl("inboximg"), self._img)
            parts.append(f"<img src='inboximg' width='{w}'>")
        self.setHtml("<div style='white-space:pre-wrap;'>" + "".join(
            ("<br>" + x) if (i and x.startswith("<img src='inboximg'")) else x for i, x in enumerate(parts)) + "</div>")
        self._fit()

    _text_value = ""

    def _text_cache_text(self) -> str:
        return self._text_value

    def set_all(self, text: str, img: QImage | None):
        self._text_value = text
        self.set_content(text, img)

    def _fit(self):
        w = max(80, self.viewport().width())
        self.document().setTextWidth(w)
        self.setFixedHeight(int(self.document().size().height()) + 8)

    def resizeEvent(self, e):
        super().resizeEvent(e)
        w = self.viewport().width()
        if abs(w - self._last_w) > 6:
            self._last_w = w
            if self._img is not None or "$" in self._text_value or "\\" in self._text_value:
                self._render()
            else:
                self._fit()


class InboxEntryWidget(QFrame):
    def __init__(self, entry: dict, panel):
        super().__init__()
        self.entry = entry
        self.panel = panel
        self.setObjectName("inboxEntry")
        self.setStyleSheet("#inboxEntry { background-color: #1e2229; border: 1px solid #2b303a; border-radius: 8px; }")
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 6, 8, 8)
        lay.setSpacing(2)
        head = QHBoxLayout()
        head.setSpacing(6)
        self.lbl_time = QLabel(_inbox_time_label(entry.get("created", "")))
        self.lbl_time.setStyleSheet("color: #7d8594; font-size: 11px; background: transparent; border: none;")
        head.addWidget(self.lbl_time)
        self.lbl_meta = QLabel()
        self.lbl_meta.setTextFormat(Qt.TextFormat.RichText)
        self.lbl_meta.setStyleSheet("font-size: 11px; background: transparent; border: none;")
        head.addWidget(self.lbl_meta, 1)
        btn_del = QToolButton()
        btn_del.setText("×")
        btn_del.setToolTip("Ta bort inlägget (kan ångras)")
        btn_del.setAutoRaise(True)
        btn_del.clicked.connect(lambda: panel.remove_entry(entry["id"]))
        head.addWidget(btn_del)
        lay.addLayout(head)
        self.body = InboxBody()
        self.body.menuRequested.connect(lambda sel, gp: panel.show_entry_menu(entry["id"], sel, gp))
        img = QImage.fromData(entry["image"]) if entry.get("image") else None
        self.body.set_all(entry.get("text", ""), img)
        lay.addWidget(self.body)
        self.refresh_meta()

    def refresh_meta(self):
        bits = []
        for t in self.entry.get("tags", []):
            bits.append(f"<span style='color:{get_tag_color(t).name()}; font-weight:600;'>#{html.escape(t)}</span>")
        sent = self.entry.get("sent", [])
        if sent:
            bits.append("<span style='color:#7d8594;'>↪ " + html.escape(", ".join(sent[-3:])) + "</span>")
        self.lbl_meta.setText(" &nbsp;".join(bits))


class InboxPanel(QWidget):
    """Chattliknande inkorg: dumpa text och bilder nu, sortera dem senare via högerklick."""
    changed = pyqtSignal()
    closeRequested = pyqtSignal()

    def __init__(self):
        super().__init__()
        self.entries: list[dict] = []
        self._widgets: dict[str, InboxEntryWidget] = {}
        self._removed: list[tuple[int, dict]] = []
        self._pending_images: list[QImage] = []
        # Sätts av MainWindow:
        self.targets_cb = lambda: {"boards": [], "editors": []}
        self.send_cb = None            # (kind, target_widget_or_None, payload) -> bool
        self.define_tag_cb = None      # (namn) -> None
        self._build()

    def _build(self):
        lay = QVBoxLayout(self)
        lay.setContentsMargins(4, 0, 0, 0)
        lay.setSpacing(6)
        head = QHBoxLayout()
        title = QLabel("INKORG")
        title.setStyleSheet("font-weight: 600; font-size: 11px; letter-spacing: 0.6px; color: #8f97a8;")
        head.addWidget(title)
        self.lbl_count = QLabel("")
        self.lbl_count.setStyleSheet("color:#7d8594; font-size:11px; background: transparent;")
        head.addWidget(self.lbl_count)
        head.addStretch()
        self.btn_undo = QPushButton("Ångra")
        self.btn_undo.setToolTip("Ångra senaste borttagningen")
        self.btn_undo.clicked.connect(self.undo_remove)
        self.btn_undo.setEnabled(False)
        head.addWidget(self.btn_undo)
        btn_close = QToolButton()
        btn_close.setText("×")
        btn_close.setAutoRaise(True)
        btn_close.setToolTip("Dölj inkorgen (Ctrl+Skift+I)")
        btn_close.clicked.connect(self.closeRequested.emit)
        head.addWidget(btn_close)
        lay.addLayout(head)

        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.scroll.setFrameShape(QFrame.Shape.NoFrame)
        self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.feed = QWidget()
        self.feed_lay = QVBoxLayout(self.feed)
        self.feed_lay.setContentsMargins(0, 0, 6, 0)
        self.feed_lay.setSpacing(8)
        self.feed_lay.addStretch(1)
        self.scroll.setWidget(self.feed)
        lay.addWidget(self.scroll, 1)

        self.empty_hint = QLabel("Inkorgen är tom.\nDumpa idéer, observationer, citat och frågor här – "
                                 "sortera dem senare med högerklick.")
        self.empty_hint.setWordWrap(True)
        self.empty_hint.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.empty_hint.setStyleSheet("color:#6f7787; padding: 20px;")
        self.feed_lay.insertWidget(0, self.empty_hint)

        self.pending_bar = QHBoxLayout()
        self.pending_bar.setSpacing(6)
        self.pending_holder = QWidget()
        self.pending_holder.setLayout(self.pending_bar)
        self.pending_holder.hide()
        lay.addWidget(self.pending_holder)

        self.input = InboxInput()
        self.input.submitted.connect(self.submit)
        self.input.imagePasted.connect(self.add_pending_image)
        lay.addWidget(self.input)
        btn_send = QPushButton("Lägg till i inkorgen")
        btn_send.setProperty("accent", True)
        btn_send.clicked.connect(self.submit)
        lay.addWidget(btn_send)
        self._update_state()

    # ----- data -----
    def get_data(self) -> list[dict]:
        out = []
        for e in self.entries:
            d = {"id": e["id"], "created": e.get("created", ""), "text": e.get("text", ""),
                 "tags": list(e.get("tags", [])), "sent": list(e.get("sent", []))}
            if e.get("image"):
                png = e["image"]
                d["image_b64"] = _asset_or_b64(("inbox", e["id"]), ".png", lambda b=png: b)
            out.append(d)
        return out

    def set_data(self, data):
        self.entries = []
        self._removed.clear()
        self._pending_images.clear()
        self._refresh_pending()
        for d in data if isinstance(data, list) else []:
            if not isinstance(d, dict):
                continue
            img = None
            if d.get("image_b64"):
                try:
                    img = base64.b64decode(d["image_b64"]) or None
                except Exception:
                    img = None
            text = str(d.get("text", ""))
            if not text and img is None:
                continue
            self.entries.append({
                "id": str(d.get("id") or uuid.uuid4()), "created": str(d.get("created", "")),
                "text": text, "image": img,
                "tags": _unique_tags(",".join(str(t) for t in d.get("tags", []))) if isinstance(d.get("tags"), list) else [],
                "sent": [str(s) for s in d.get("sent", [])] if isinstance(d.get("sent"), list) else [],
            })
        self._rebuild()

    def _entry(self, eid: str) -> dict | None:
        for e in self.entries:
            if e["id"] == eid:
                return e
        return None

    # ----- visning -----
    def _rebuild(self):
        for w in self._widgets.values():
            w.setParent(None)
            w.deleteLater()
        self._widgets.clear()
        for e in self.entries:
            self._append_widget(e)
        self._update_state()
        QTimer.singleShot(0, self.scroll_to_end)

    def _append_widget(self, e: dict):
        w = InboxEntryWidget(e, self)
        self.feed_lay.insertWidget(self.feed_lay.count() - 1, w)
        self._widgets[e["id"]] = w

    def _update_state(self):
        n = len(self.entries)
        self.lbl_count.setText(f"{n} inlägg" if n else "")
        self.empty_hint.setVisible(n == 0)
        self.btn_undo.setEnabled(bool(self._removed))

    def scroll_to_end(self):
        bar = self.scroll.verticalScrollBar()
        bar.setValue(bar.maximum())

    def focus_entry(self, eid: str):
        w = self._widgets.get(eid)
        if w is not None:
            self.scroll.ensureWidgetVisible(w, 0, 40)
            w.setStyleSheet("#inboxEntry { background-color: #26303f; border: 1px solid #5b8def; border-radius: 8px; }")
            QTimer.singleShot(1600, lambda: w.setStyleSheet(
                "#inboxEntry { background-color: #1e2229; border: 1px solid #2b303a; border-radius: 8px; }"))

    # ----- inmatning -----
    def add_pending_image(self, img: QImage):
        self._pending_images.append(img)
        self._refresh_pending()
        self.input.setFocus()

    def _refresh_pending(self):
        while self.pending_bar.count():
            it = self.pending_bar.takeAt(0)
            if it.widget():
                it.widget().deleteLater()
        for i, img in enumerate(self._pending_images):
            lbl = QToolButton()
            lbl.setIcon(QIcon(QPixmap.fromImage(img.scaled(64, 64, Qt.AspectRatioMode.KeepAspectRatio,
                                                           Qt.TransformationMode.SmoothTransformation))))
            lbl.setIconSize(QSize(64, 64))
            lbl.setToolTip("Klicka för att ta bort bilden")
            lbl.clicked.connect(lambda _=False, k=i: self._drop_pending(k))
            self.pending_bar.addWidget(lbl)
        self.pending_bar.addStretch()
        self.pending_holder.setVisible(bool(self._pending_images))

    def _drop_pending(self, k: int):
        if 0 <= k < len(self._pending_images):
            self._pending_images.pop(k)
            self._refresh_pending()

    def submit(self):
        text = self.input.toPlainText().strip()
        imgs = list(self._pending_images)
        if not text and not imgs:
            return
        tags = []
        # "#tagg" i texten blir taggar på inlägget (texten behålls oförändrad)
        for m in re.finditer(r"(?<!\w)#([^\s#,.;:!?()]+)", text):
            if m.group(1) not in tags:
                tags.append(m.group(1))
        self.input.clear()
        self._pending_images.clear()
        self._refresh_pending()
        if not imgs:
            self.add_entry(text, None, tags)
        else:
            for i, img in enumerate(imgs):
                self.add_entry(text if i == 0 else "", _qimage_png_bytes(img), tags if i == 0 else [])

    def add_entry(self, text: str, png: bytes | None, tags: list[str] | None = None) -> dict:
        e = {"id": str(uuid.uuid4()), "created": time.strftime("%Y-%m-%dT%H:%M:%S"),
             "text": text, "image": png, "tags": list(tags or []), "sent": []}
        self.entries.append(e)
        self._append_widget(e)
        self._update_state()
        QTimer.singleShot(0, self.scroll_to_end)
        self.changed.emit()
        return e

    # ----- borttagning -----
    def remove_entry(self, eid: str):
        e = self._entry(eid)
        if e is None:
            return
        idx = self.entries.index(e)
        self.entries.pop(idx)
        self._removed.append((idx, e))
        del self._removed[:-30]
        w = self._widgets.pop(eid, None)
        if w is not None:
            w.setParent(None)
            w.deleteLater()
        self._update_state()
        self.changed.emit()

    def undo_remove(self):
        if not self._removed:
            return
        idx, e = self._removed.pop()
        idx = min(idx, len(self.entries))
        self.entries.insert(idx, e)
        self._rebuild()
        self.changed.emit()

    # ----- taggar -----
    def all_tags(self) -> set[str]:
        return {t for e in self.entries for t in e.get("tags", [])}

    def tagged_items(self) -> list[dict]:
        return [{"id": e["id"], "text": e.get("text", "") or "(bild)", "tags": list(e["tags"]),
                 "created": e.get("created", ""), "has_image": bool(e.get("image"))}
                for e in self.entries if e.get("tags")]

    def replace_tag(self, old: str, new: str | None) -> int:
        n = 0
        for e in self.entries:
            if old in e.get("tags", []):
                e["tags"] = _replace_in_list(e["tags"], old, new)
                n += 1
                w = self._widgets.get(e["id"])
                if w:
                    w.refresh_meta()
        if n:
            self.changed.emit()
        return n

    def edit_entry_tags(self, eid: str):
        e = self._entry(eid)
        if e is None:
            return
        new = ask_tags(self, "Tagga inlägg", "Taggar separerade med kommatecken:", list(e.get("tags", [])))
        if new is not None:
            e["tags"] = new
            self._widgets[eid].refresh_meta()
            self.changed.emit()

    # ----- högerklicksmeny -----
    def show_entry_menu(self, eid: str, selection: str, global_pos):
        e = self._entry(eid)
        if e is None:
            return
        menu = QMenu(self)
        what = "markeringen" if selection else "inlägget"
        act_copy = menu.addAction("Kopiera") if selection else None
        menu.addSeparator() if selection else None

        act_def = None
        if selection:
            name = " ".join(selection.split())[:40]
            act_def = menu.addAction(f"Skapa tagg: #{name}")
        act_tag = menu.addAction("Tagga inlägget...")
        menu.addSeparator()

        targets = self.targets_cb()
        send_actions: dict = {}
        m_board = menu.addMenu(f"Skicka {what} till anslagstavla")
        for title, widget in targets.get("boards", []):
            send_actions[m_board.addAction(title)] = ("board", widget)
        m_board.addSeparator()
        send_actions[m_board.addAction("Ny anslagstavla...")] = ("board", None)
        m_doc = menu.addMenu(f"Skicka {what} till textdokument")
        for title, widget in targets.get("editors", []):
            send_actions[m_doc.addAction(title)] = ("editor", widget)
        m_doc.addSeparator()
        send_actions[m_doc.addAction("Nytt textdokument...")] = ("editor", None)
        menu.addSeparator()
        act_del = menu.addAction("Ta bort inlägget")

        chosen = menu.exec(global_pos)
        if chosen is None:
            return
        if act_copy is not None and chosen == act_copy:
            QApplication.clipboard().setText(selection)
        elif act_def is not None and chosen == act_def:
            if self.define_tag_cb:
                self.define_tag_cb(name.lstrip("#"))
        elif chosen == act_tag:
            self.edit_entry_tags(eid)
        elif chosen == act_del:
            self.remove_entry(eid)
        elif chosen in send_actions and self.send_cb is not None:
            kind, widget = send_actions[chosen]
            payload = {"text": selection if selection else e.get("text", ""),
                       "image": None if selection else e.get("image"),
                       "tags": list(e.get("tags", []))}
            title = self.send_cb(kind, widget, payload)
            if title:
                if title not in e["sent"]:
                    e["sent"].append(title)
                self._widgets[eid].refresh_meta()
                self.changed.emit()


# =====================================================================
# HUVUDFÖNSTER
# =====================================================================

# =====================================================================
# PROJEKTFIL (ZIP-behållare med project.json + assets/, äldre ren JSON läses fortfarande)
# =====================================================================

_ASSET_EXT = {"image_b64": ".png", "pdf_b64": ".pdf", "gif_b64": ".gif"}


_ASSET_SINK = None   # sätts under sparning/autosparning; då skrivs stora filer direkt, utan Base64-omvägar


class AssetSink:
    """Tar emot stora binärfiler (PDF, bilder) vid sparning och ger tillbaka referenser.

    * Zip-läge (store_dir=None): samlar bytes i self.blobs för arkivet.
    * Katalogläge (autosparning): filerna lagras innehållsadresserat som assets/<sha256>.<ext>.
      Ett digest-minne gör att oförändrade filer varken läses, kodas eller skrivs om."""

    def __init__(self, store_dir: str | None = None, cache: dict | None = None):
        self.store_dir = store_dir
        self.cache = cache if cache is not None else {}
        self.blobs: dict[str, bytes] = {}
        self.used: set[str] = set()
        self._local: dict = {}

    def ref(self, key, ext: str, producer) -> dict:
        name = None
        if self.store_dir:
            digest = self.cache.get(key)
            if digest:
                cand = f"assets/{digest}{ext}"
                if os.path.exists(os.path.join(self.store_dir, cand)):
                    name = cand
            if name is None:
                blob = producer()
                digest = hashlib.sha256(blob).hexdigest()
                name = f"assets/{digest}{ext}"
                full = os.path.join(self.store_dir, name)
                if not os.path.exists(full):
                    os.makedirs(os.path.dirname(full), exist_ok=True)
                    with open(full + ".part", "wb") as f:
                        f.write(blob)
                    os.replace(full + ".part", full)
                self.cache[key] = digest
        else:
            name = self._local.get(key)
            if name is None:
                blob = producer()
                name = f"assets/{hashlib.sha256(blob).hexdigest()}{ext}"
                self.blobs.setdefault(name, blob)
                self._local[key] = name
        self.used.add(name)
        return {"$asset": name}


def _asset_or_b64(key, ext: str, producer):
    sink = _ASSET_SINK
    if sink is None:
        return base64.b64encode(producer()).decode("ascii")
    return sink.ref(key, ext, producer)


def _pixmap_png_bytes(pm: QPixmap) -> bytes:
    buf = QBuffer()
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    pm.save(buf, "PNG")
    return bytes(buf.data())


class _DirAssets:
    """Läser tillgångar ur en autosparningskatalog (samma gränssnitt som ZipFile.read)."""

    def __init__(self, root: str):
        self.root = os.path.abspath(root)

    def read(self, name: str) -> bytes:
        full = os.path.abspath(os.path.join(self.root, name))
        if not full.startswith(self.root + os.sep):
            raise KeyError(name)
        try:
            with open(full, "rb") as f:
                return f.read()
        except OSError:
            raise KeyError(name)


def write_recovery_dir(root: str, project_data: dict, used: set):
    """Skriver autosparningen: project.json (atomiskt) + innehållsadresserade filer. Rensar sedan oanvända filer."""
    payload = dict(project_data)
    payload["format"] = "cwproj_zip_v1"
    slim = _externalize(payload, {})
    os.makedirs(os.path.join(root, "assets"), exist_ok=True)
    tmp = os.path.join(root, "project.json.part")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(slim, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(tmp, os.path.join(root, "project.json"))
    keep = {n.split("/", 1)[1] for n in used}
    for fname in os.listdir(os.path.join(root, "assets")):
        if fname not in keep:
            try:
                os.remove(os.path.join(root, "assets", fname))
            except OSError:
                pass


def read_recovery_dir(root: str) -> dict:
    with open(os.path.join(root, "project.json"), "r", encoding="utf-8") as f:
        slim = json.load(f)
    return _internalize(slim, _DirAssets(root))


def _add_asset(assets: dict, index: dict, blob: bytes, ext: str) -> str:
    """Lägger in en fil i arkivet; identiskt innehåll lagras bara en gång."""
    digest = hashlib.sha256(blob).hexdigest()
    key = (digest, ext)
    if key not in index:
        name = f"assets/{len(index):04d}{ext}"
        index[key] = name
        assets[name] = blob
    return index[key]


def _externalize(node, assets: dict, index: dict | None = None):
    """Flyttar Base64-data (PDF, bilder) ur JSON till separata filer i zip-arkivet."""
    if index is None:
        index = {}
    if isinstance(node, dict):
        out = {}
        for k, v in node.items():
            if k in _ASSET_EXT and isinstance(v, str) and v:
                out[k] = {"$asset": _add_asset(assets, index, base64.b64decode(v), _ASSET_EXT[k])}
            elif k == "images" and isinstance(v, dict):
                imgs = {}
                for iname, b64 in v.items():
                    if isinstance(b64, str) and b64:
                        imgs[iname] = {"$asset": _add_asset(assets, index, base64.b64decode(b64), ".png")}
                    else:
                        imgs[iname] = b64
                out[k] = imgs
            else:
                out[k] = _externalize(v, assets, index)
        return out
    if isinstance(node, list):
        return [_externalize(v, assets, index) for v in node]
    return node


def _internalize(node, zf: zipfile.ZipFile):
    if isinstance(node, dict):
        if set(node.keys()) == {"$asset"}:
            name = str(node["$asset"])
            if not name.startswith("assets/") or ".." in name:
                return ""
            try:
                return base64.b64encode(zf.read(name)).decode("ascii")
            except KeyError:
                return ""
        return {k: _internalize(v, zf) for k, v in node.items()}
    if isinstance(node, list):
        return [_internalize(v, zf) for v in node]
    return node


def _looks_incompressible(blob: bytes) -> bool:
    """Provpackar några delar av filen. Skannade PDF:er (JPEG inuti), GIF m.m. går inte att packa mer, och då
    är det onödigt att låta Ctrl+S vänta på att försöka."""
    n = len(blob)
    if n < 1_000_000:
        return False
    step = 128 * 1024
    probes = [blob[i:i + step] for i in (0, n // 2 - step // 2, n - step)]
    raw = sum(len(x) for x in probes)
    packed = sum(len(zlib.compress(x, 1)) for x in probes)
    return packed > raw * 0.92


def write_project_file(path: str, project_data: dict, blobs: dict | None = None):
    """Skriver atomiskt (temporärfil + byte), så att en krasch aldrig förstör en befintlig sparfil.
    Temporärfilen har ett fast namn (<fil>.part) och blir därför aldrig kvar i flera exemplar."""
    assets: dict[str, bytes] = {}
    payload = dict(project_data)
    payload["format"] = "cwproj_zip_v1"
    slim = _externalize(payload, assets)
    assets.update(blobs or {})
    tmp_path = os.path.abspath(path) + ".part"
    try:
        with zipfile.ZipFile(tmp_path, "w") as zf:
            zf.writestr("project.json", json.dumps(slim, ensure_ascii=False, separators=(",", ":")),
                        compress_type=zipfile.ZIP_DEFLATED, compresslevel=6)
            for name, blob in assets.items():
                if name.endswith(".png") or _looks_incompressible(blob):   # redan komprimerat → packa inte (tar bara tid)
                    zf.writestr(name, blob, compress_type=zipfile.ZIP_STORED)
                else:                           # PDF med mest text kan packas ihop en del; nivå 1 är snabb
                    zf.writestr(name, blob, compress_type=zipfile.ZIP_DEFLATED, compresslevel=1)
        os.replace(tmp_path, path)
    except Exception:
        try:
            os.remove(tmp_path)
        except OSError:
            pass
        raise


def read_project_file(path: str) -> dict:
    if os.path.isdir(path):
        return read_recovery_dir(path)
    with open(path, "rb") as f:
        head = f.read(4)
    if head[:2] == b"PK":
        with zipfile.ZipFile(path, "r") as zf:
            slim = json.loads(zf.read("project.json").decode("utf-8"))
            return _internalize(slim, zf)
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


REFINED_DARK_STYLESHEET = f"""
QMainWindow, QWidget {{
    background-color: #121417;
    color: #e2e6ed;
    font-family: 'Segoe UI', sans-serif;
    font-size: 13px;
}}
QMenuBar {{
    background-color: #16191e;
    color: #cfd5e0;
    border-bottom: 1px solid #272c36;
    padding: 2px 4px;
}}
QMenuBar::item:selected {{
    background-color: #252b36;
    border-radius: 3px;
}}
QMenu {{
    background-color: #1a1e24;
    color: #e2e6ed;
    border: 1px solid #2f3542;
    padding: 4px;
}}
QMenu::item {{
    padding: 5px 14px;
    border-radius: 3px;
}}
QMenu::item:selected {{
    background-color: {ACCENT_COLOR};
    color: #ffffff;
}}
QTabWidget::pane {{
    border: 1px solid #272c36;
    border-radius: 4px;
    background-color: #15181d;
}}
QTabBar::tab {{
    background-color: #181b20;
    color: #8f97a8;
    padding: 7px 16px;
    border: 1px solid #272c36;
    border-bottom: none;
    margin-right: 2px;
    border-top-left-radius: 4px;
    border-top-right-radius: 4px;
}}
QTabBar::tab:selected {{
    background-color: #20252e;
    color: #ffffff;
    font-weight: 600;
}}
QTabBar::tab:hover:!selected {{
    background-color: #1c2027;
    color: #c5cddb;
}}
QPushButton, QFontComboBox, QSpinBox, QComboBox, QLineEdit {{
    background-color: #1c2027;
    color: #e2e6ed;
    border: 1px solid #2e3440;
    padding: 4px 9px;
    border-radius: 4px;
}}
QPushButton:hover, QComboBox:hover, QLineEdit:focus, QSpinBox:focus, QFontComboBox:focus {{
    border: 1px solid #495366;
}}
QPushButton:pressed {{
    background-color: #252b36;
}}
QPushButton:checked {{
    background-color: {ACCENT_COLOR};
    border: 1px solid {ACCENT_COLOR};
    color: #ffffff;
}}
QPushButton[accent="true"] {{
    background-color: #253754;
    border: 1px solid #3c5d8c;
    color: #e8f0ff;
    font-weight: 600;
}}
QPushButton[accent="true"]:hover {{
    background-color: #2d4366;
    border: 1px solid {ACCENT_COLOR};
}}
QComboBox QAbstractItemView, QListWidget, QTreeWidget {{
    background-color: #171a1f;
    color: #e2e6ed;
    selection-background-color: #2b4368;
    selection-color: #ffffff;
    border: 1px solid #2e3440;
    border-radius: 4px;
}}
QTreeWidget::item {{
    padding: 4px 6px;
    border-radius: 3px;
}}
QTreeWidget::item:selected {{
    background-color: #2b4368;
    color: #ffffff;
}}
QSplitter::handle {{
    background-color: #222630;
    width: 3px;
}}
QCheckBox {{
    color: #c5cddb;
    spacing: 5px;
}}
QStatusBar {{
    background-color: #16191e;
    color: #8f97a8;
    border-top: 1px solid #272c36;
    font-size: 12px;
}}
"""


class AutoScrollTabBar(QTabBar):
    """Flikrad som rullar automatiskt när man drar en flik mot vänster/höger kant."""
    EDGE = 44

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setUsesScrollButtons(True)
        self.setElideMode(Qt.TextElideMode.ElideNone)
        self.setExpanding(False)
        self.setMovable(True)
        self._timer = QTimer(self)
        self._timer.setInterval(60)
        self._timer.timeout.connect(self._auto_scroll)
        self._direction = 0
        self._last_pos = QPoint()

    def _scroll_button(self, direction: int):
        want = Qt.ArrowType.LeftArrow if direction < 0 else Qt.ArrowType.RightArrow
        for btn in self.findChildren(QToolButton):
            if btn.arrowType() == want and btn.isVisible() and btn.isEnabled():
                return btn
        return None

    def mouseMoveEvent(self, event):
        super().mouseMoveEvent(event)
        if not (event.buttons() & Qt.MouseButton.LeftButton):
            self._stop()
            return
        self._last_pos = event.position().toPoint()
        x = self._last_pos.x()
        if x < self.EDGE:
            self._direction = -1
        elif x > self.width() - self.EDGE:
            self._direction = 1
        else:
            self._direction = 0
        if self._direction:
            if not self._timer.isActive():
                self._timer.start()
        else:
            self._timer.stop()

    def mouseReleaseEvent(self, event):
        self._stop()
        super().mouseReleaseEvent(event)

    def wheelEvent(self, event):
        """Mushjulet rullar flikraden i sidled (i stället för att byta aktiv flik)."""
        delta = event.angleDelta().y() or event.angleDelta().x()
        if delta == 0:
            event.ignore()
            return
        btn = self._scroll_button(-1 if delta > 0 else 1)
        steps = max(1, abs(delta) // 120)
        for _ in range(steps):
            if btn is None or not btn.isEnabled():
                break
            btn.click()
        event.accept()

    def _stop(self):
        self._direction = 0
        self._timer.stop()

    def _auto_scroll(self):
        if not self._direction:
            self._timer.stop()
            return
        btn = self._scroll_button(self._direction)
        if btn is None:
            return
        btn.click()
        # Låt den dragna fliken följa med efter rullningen.
        gp = self.mapToGlobal(QPointF(self._last_pos))
        ev = QMouseEvent(QMouseEvent.Type.MouseMove, QPointF(self._last_pos), gp,
                         Qt.MouseButton.NoButton, Qt.MouseButton.LeftButton, Qt.KeyboardModifier.NoModifier)
        QApplication.sendEvent(self, ev)


class CalmStatusBar(QStatusBar):
    """I lugnt gränssnitt försvinner tillfälliga meddelanden snabbare."""
    calm = False

    def showMessage(self, text: str, timeout: int = 0):
        if self.calm and timeout > 2500:
            timeout = 2500
        super().showMessage(text, timeout)


class WriterTabWidget(QTabWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setTabBar(AutoScrollTabBar(self))
        self.setUsesScrollButtons(True)

    def relayout_tabs(self):
        """Tvingar flikraden att räkna om flikarnas storlek (efter att många flikar skapats på en gång kan de annars
        stå kvar med fel storlek tills man byter flik)."""
        bar = self.tabBar()
        for i in range(bar.count()):
            bar.setTabText(i, bar.tabText(i))
        bar.setElideMode(Qt.TextElideMode.ElideNone)
        bar.setUsesScrollButtons(True)
        bar.updateGeometry()
        bar.update()


class ProjectTree(QTreeWidget):
    """Projektträd där objekt kan dras till kategorier (kopiering, inte flytt)."""
    dropped = pyqtSignal(object, object)   # (källpayload, målpayload)
    deleteRequested = pyqtSignal(object)   # item
    reordered = pyqtSignal(object, object, bool, object)   # (källpayload, målpayload, före?, behållare)
    moveRequested = pyqtSignal(object, int)                # (item, -1 upp / +1 ner)
    categoryMoved = pyqtSignal(str, object)                # (kategori-id, ny överkategori-id eller None = huvudkategori)
    category_drop_ok = None                                # sätts av MainWindow: (kategori-id, ny överkategori) -> bool

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setDragEnabled(True)
        self.setAcceptDrops(True)
        self.setDropIndicatorShown(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DragDrop)
        self.setDefaultDropAction(Qt.DropAction.CopyAction)
        self.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)

    MIME = "application/x-completewriterpro-item"

    def mimeTypes(self):
        return [self.MIME]

    def mimeData(self, items):
        # Qts standardserialisering av trädobjekt (som innehåller flikreferenser) kan krascha.
        md = QMimeData()
        md.setData(self.MIME, b"1")
        return md

    def supportedDropActions(self):
        return Qt.DropAction.CopyAction

    _drop_line = None

    def _sibling_reorder(self, pos):
        """(src, target, före?, linjens y) om drag och mål är syskon i samma grupp, annars None."""
        target = self.itemAt(pos)
        src = self.currentItem()
        if not target or not src or target is src or src.parent() is None or src.parent() is not target.parent():
            return None
        sp = src.data(0, Qt.ItemDataRole.UserRole)
        tp = target.data(0, Qt.ItemDataRole.UserRole)
        if not (sp and tp and sp[0] == "widget" and tp[0] == "widget"):
            return None
        rect = self.visualItemRect(target)
        before = pos.y() < rect.center().y()
        if before:
            y = rect.top()
        else:
            last = target
            while last.isExpanded() and last.childCount():
                last = last.child(last.childCount() - 1)
            y = self.visualItemRect(last).bottom()
        return src, target, before, y

    def _category_drop(self, pos):
        """För en dragen kategori: (giltigt?, ny överkategori eller None). Släpp på en kategori = underkategori;
        släpp utanför (tomt utrymme, standardgrupp eller objekt utan kategori) = huvudkategori."""
        src = self.currentItem()
        sp = src.data(0, Qt.ItemDataRole.UserRole) if src else None
        if not sp or sp[0] != "cat":
            return False, None
        target = self.itemAt(pos)
        new_parent = None
        if target is not None:
            tp = target.data(0, Qt.ItemDataRole.UserRole)
            key = target.data(0, Qt.ItemDataRole.UserRole + 1) or ""
            if tp and tp[0] == "cat":
                new_parent = tp[1]
            elif tp and tp[0] in ("widget", "heading"):
                node = target.parent()
                while node is not None:                  # ett objekt i en kategori räknas som den kategorin
                    np_ = node.data(0, Qt.ItemDataRole.UserRole)
                    if np_ and np_[0] == "cat":
                        new_parent = np_[1]
                        break
                    node = node.parent()
            elif not str(key).startswith("def:"):
                return False, None
        ok = True if self.category_drop_ok is None else bool(self.category_drop_ok(sp[1], new_parent))
        return ok, new_parent

    def paintEvent(self, event):
        super().paintEvent(event)
        if self._drop_line is not None:
            painter = QPainter(self.viewport())
            painter.setPen(QPen(QColor(ACCENT_COLOR), 2))
            painter.drawLine(4, self._drop_line, self.viewport().width() - 4, self._drop_line)
            painter.end()

    def dragLeaveEvent(self, event):
        self._drop_line = None
        self.viewport().update()
        super().dragLeaveEvent(event)

    def dragMoveEvent(self, event):
        cur = self.currentItem()
        cp = cur.data(0, Qt.ItemDataRole.UserRole) if cur else None
        if cp and cp[0] == "cat":                        # en kategori dras: ny överkategori eller huvudkategori
            ok, _np = self._category_drop(event.position().toPoint())
            if self._drop_line is not None:
                self._drop_line = None
                self.viewport().update()
            if ok:
                event.setDropAction(Qt.DropAction.MoveAction)
                event.accept()
            else:
                event.ignore()
            return
        sib = self._sibling_reorder(event.position().toPoint())
        if sib is not None:                              # ändra ordning inom samma grupp
            self._drop_line = sib[3]
            self.viewport().update()
            event.setDropAction(Qt.DropAction.MoveAction)
            event.accept()
            return
        if self._drop_line is not None:
            self._drop_line = None
            self.viewport().update()
        target = self.itemAt(event.position().toPoint())
        src = self.currentItem()
        sp = src.data(0, Qt.ItemDataRole.UserRole) if src else None
        tp = target.data(0, Qt.ItemDataRole.UserRole) if target else None
        if sp and sp[0] == "widget" and tp and tp[0] in ("cat", "widget"):
            event.setDropAction(Qt.DropAction.CopyAction)
            event.accept()
        else:
            event.ignore()

    def dropEvent(self, event):
        cur = self.currentItem()
        cp = cur.data(0, Qt.ItemDataRole.UserRole) if cur else None
        if cp and cp[0] == "cat":
            ok, new_parent = self._category_drop(event.position().toPoint())
            self._drop_line = None
            self.viewport().update()
            event.setDropAction(Qt.DropAction.MoveAction)
            event.accept()
            if ok:
                self.categoryMoved.emit(cp[1], new_parent)
            return
        sib = self._sibling_reorder(event.position().toPoint())
        self._drop_line = None
        self.viewport().update()
        if sib is not None:
            src_i, tgt_i, before, _y = sib
            parent = src_i.parent()
            container = parent.data(0, Qt.ItemDataRole.UserRole) or parent.data(0, Qt.ItemDataRole.UserRole + 1)
            event.setDropAction(Qt.DropAction.MoveAction)
            event.accept()
            self.reordered.emit(src_i.data(0, Qt.ItemDataRole.UserRole), tgt_i.data(0, Qt.ItemDataRole.UserRole),
                                before, container)
            return
        target = self.itemAt(event.position().toPoint())
        src = self.currentItem()
        event.setDropAction(Qt.DropAction.CopyAction)
        event.accept()
        if not target or not src:
            return
        sp = src.data(0, Qt.ItemDataRole.UserRole)
        tp = target.data(0, Qt.ItemDataRole.UserRole)
        if sp and tp:
            parent = target.parent()
            parent_payload = parent.data(0, Qt.ItemDataRole.UserRole) if parent else None
            self.dropped.emit(sp, tp if tp[0] == "cat" else (parent_payload or tp))

    def keyPressEvent(self, event):
        if event.key() == Qt.Key.Key_Delete and self.currentItem() is not None:
            self.deleteRequested.emit(self.currentItem())
            return
        if (event.modifiers() & Qt.KeyboardModifier.AltModifier and event.key() in (Qt.Key.Key_Up, Qt.Key.Key_Down)
                and self.currentItem() is not None):
            self.moveRequested.emit(self.currentItem(), -1 if event.key() == Qt.Key.Key_Up else 1)
            return
        super().keyPressEvent(event)


class LinkManager(QObject):
    """Länkar mellan lappar (på samma eller olika anslagstavlor). Skild från taggsystemet.
    Länkarna är parvisa: en länkad text pekar på exakt en lapp, och den lappen pekar tillbaka (brickan "↩ länk").
    En lapp kan ha flera utgående och flera inkommande länkar. Allt identifieras med lappens id, så flytt och
    namnbyten påverkar inte."""

    def __init__(self, win):
        super().__init__(win)
        self.win = win
        self.pick = None                   # (källlapp, start, slut) medan man väljer mål
        self._saved_cursors = {}
        self._prune_pending = False

    # ----- uppslag -----
    def all_notes(self):
        for bt in self.win.board_tabs:
            for n in list(bt._notes):
                yield n, bt

    def find(self, node_id):
        if not node_id:
            return None, None
        for bt in self.win.board_tabs:
            it = bt._item_by_id.get(node_id)
            if isinstance(it, NoteCard) and it in bt._notes:
                return it, bt
        return None, None

    def _title_of(self, note, bt) -> str:
        t = " ".join(note.text_item.toPlainText().split())
        return (t[:40] + "…" if len(t) > 40 else t) or "(tom lapp)"

    def describe_incoming(self, note) -> str:
        srcs = [i for i in note.link_from if self.find(i)[0] is not None]
        if len(srcs) == 1:
            return self.describe(srcs[0], incoming=True)
        return f"Länkad från {len(srcs)} lappar – klicka för att välja"

    def open_sources(self, note, screen_pos):
        """Klick på ↩-brickan: en källa går direkt dit, flera ger en lista att välja i."""
        srcs = [i for i in note.link_from if self.find(i)[0] is not None]
        if not srcs:
            self.prune()
            return
        if len(srcs) == 1:
            self.go_to(srcs[0])
            return
        menu = QMenu(self.win)
        acts = {}
        for sid in srcs:
            n, bt = self.find(sid)
            acts[menu.addAction(f"«{self._title_of(n, bt)}» – {bt.board_title}")] = sid
        chosen = menu.exec(screen_pos.toPoint() if hasattr(screen_pos, "toPoint") else screen_pos)
        if chosen in acts:
            self.go_to(acts[chosen])

    def describe(self, node_id, incoming: bool = False) -> str:
        note, bt = self.find(node_id)
        if note is None:
            return "Länkmålet finns inte längre"
        where = f"«{self._title_of(note, bt)}» på {bt.board_title}"
        return ("Länkad från " if incoming else "Gå till ") + where

    def hint(self, text: str, ms: int = 6000):
        self.win.status_bar.showMessage(text, ms)

    # ----- tillstånd -----
    def snapshot(self, ids) -> dict:
        out = {}
        for i in ids:
            n, _bt = self.find(i)
            if n is not None:
                out[i] = ([tuple(l) for l in n.get_links()], list(n.link_from))
        return out

    def apply(self, snap: dict):
        boards = set()
        for nid, (links, frm) in snap.items():
            n, bt = self.find(nid)
            if n is None:
                continue
            links = [tuple(l) for l in links]
            if [tuple(l) for l in n.get_links()] != links:
                n.set_links(links)
                boards.add(bt)
            if n.link_from != list(frm):
                n.link_from = list(frm)
                n.update()
                boards.add(bt)
        for bt in boards:
            bt.boardChanged.emit()

    def prune(self, record: bool = False) -> dict:
        """Tar bort länkar vars mål saknas (texten blir vanlig text) och brickor vars källa saknas.
        Med record=True returneras det som fanns före, så att en ångra kan lägga tillbaka det."""
        notes = {n.node_id: (n, bt) for n, bt in self.all_notes()}
        before, boards = {}, set()
        for nid, (n, bt) in notes.items():
            links = n.get_links()
            keep = [l for l in links if l[2] in notes and nid in notes[l[2]][0].link_from]
            if len(keep) != len(links):
                before.setdefault(nid, ([tuple(l) for l in links], list(n.link_from)))
                n.set_links(keep)
                boards.add(bt)
        for nid, (n, bt) in notes.items():
            if n.link_from:
                valid = []
                for sid in dict.fromkeys(n.link_from):
                    src = notes.get(sid)
                    if src is not None and any(l[2] == nid for l in src[0].get_links()):
                        valid.append(sid)
                if valid != n.link_from:
                    before.setdefault(nid, ([tuple(l) for l in n.get_links()], list(n.link_from)))
                    n.link_from = valid
                    n.update()
                    boards.add(bt)
        for bt in boards:
            bt.boardChanged.emit()
        return before if record else {}

    def prune_soon(self):
        if not self._prune_pending:
            self._prune_pending = True
            QTimer.singleShot(0, self._do_prune)

    def _do_prune(self):
        self._prune_pending = False
        self.prune()

    # ----- skapa -----
    def begin_pick(self, src, start: int, end: int):
        text = src.text_item.toPlainText()
        while start < end and text[start:start + 1].isspace():
            start += 1
        while end > start and text[end - 1:end].isspace():
            end -= 1
        if end <= start:
            return
        self.pick = (src, start, end)
        for bt in self.win.board_tabs:
            vp = bt.view.viewport()
            self._saved_cursors[bt] = vp.cursor().shape()
            vp.setCursor(Qt.CursorShape.CrossCursor)
        QApplication.instance().installEventFilter(self)
        snippet = text[start:end]
        snippet = snippet[:40] + "…" if len(snippet) > 40 else snippet
        self.hint(f"Länkar «{snippet}» – klicka på lappen den ska peka på (byt tavla fritt). Esc avbryter.", 0)

    def cancel_pick(self, message: str | None = None):
        if self.pick is None:
            return
        self.pick = None
        QApplication.instance().removeEventFilter(self)
        for bt, shape in self._saved_cursors.items():
            try:
                bt.view.viewport().setCursor(shape)
            except RuntimeError:
                pass
        self._saved_cursors.clear()
        self.win.status_bar.clearMessage()
        if message:
            self.hint(message)

    def eventFilter(self, obj, event):
        if self.pick is not None and event.type() == QEvent.Type.KeyPress and event.key() == Qt.Key.Key_Escape:
            self.cancel_pick("Länkningen avbröts.")
            return True
        return False

    def handle_pick_click(self, dst):
        src, start, end = self.pick
        self.cancel_pick()
        if dst is src:
            self.hint("En lapp kan inte länka till sig själv.")
            return
        links = src.get_links()
        if any(s < end and start < e for s, e, _t in links) or end > len(src.text_item.toPlainText()):
            self.hint("Markeringen överlappar en befintlig länk – ta bort den först.")
            return
        ids = {src.node_id, dst.node_id}
        before = self.snapshot(ids)
        src.set_links(links + [(start, end, dst.node_id)])
        if src.node_id not in dst.link_from:
            dst.link_from = dst.link_from + [src.node_id]
        dst.update()
        after = self.snapshot(ids)
        view = next((v for v in src.scene().views() if isinstance(v, CorkboardView)), None)
        cmd = LinkChangeCommand(self, before, after, "Länka lappar")
        if view is not None:
            view.undo_stack.push(cmd)
        else:
            cmd.redo()
        self.hint("Länk skapad. Klicka på den länkade texten för att hoppa dit, eller på ↩-brickan för att gå tillbaka.")

    # ----- ta bort -----
    def remove_link(self, src, target_id: str, start: int | None = None):
        """Tar bort länken (båda sidor). start anger vilken länk om samma lapp länkas flera gånger; None = alla till målet."""
        dst, _ = self.find(target_id)
        ids = {src.node_id} | ({dst.node_id} if dst is not None else set())
        before = self.snapshot(ids)
        kept = [l for l in src.get_links() if not (l[2] == target_id and (start is None or l[0] == start))]
        src.set_links(kept)
        if dst is not None and not any(l[2] == target_id for l in kept) and src.node_id in dst.link_from:
            dst.link_from = [i for i in dst.link_from if i != src.node_id]
            dst.update()
        after = self.snapshot(ids)
        view = next((v for v in src.scene().views() if isinstance(v, CorkboardView)), None)
        cmd = LinkChangeCommand(self, before, after, "Ta bort länk")
        if view is not None:
            view.undo_stack.push(cmd)
        else:
            cmd.redo()

    def remove_incoming(self, dst, src_id: str | None = None):
        """Tar bort inkommande länk(ar): från en viss lapp, eller från alla om src_id saknas."""
        for sid in ([src_id] if src_id else list(dst.link_from)):
            src, _ = self.find(sid)
            if src is None:
                dst.link_from = [i for i in dst.link_from if i != sid]
                dst.update()
            else:
                self.remove_link(src, dst.node_id)

    # ----- följ -----
    def go_to(self, node_id: str):
        note, bt = self.find(node_id)
        if note is None:
            self.hint("Länkmålet finns inte längre.")
            self.prune()
            return
        self.win.go_to_board_match_widget(bt, node_id)


class MainWindow(QMainWindow):
    APP_TITLE = "CompleteWriterPro"

    def __init__(self):
        super().__init__()
        self.resize(1380, 880)
        self.current_project_path = None
        self.has_unsaved_changes = False
        self._loading_state = False

        self.editor_tabs: list[EditorTab] = []
        self.board_tabs: list[BoardTab] = []
        self.pdf_tabs: list[PdfTab] = []
        self._closed_tabs: list[dict] = []
        self._dirty_rev = 0
        self._asset_cache: dict = {}
        self._autosaved_rev = -1
        self.categories: list[dict] = []   # [{"id","name","members":[uid],"parent":id|None}]  (parent = underkategori)
        self._tree_expanded: dict[str, bool] = {}
        self.tag_notes: dict[str, str] = {}
        self.defined_tags: list[str] = []        # förskapade taggar (sparas i projektet)

        self._search_timer = QTimer(self)
        self._search_timer.setSingleShot(True)
        self._search_timer.setInterval(250)
        self._search_timer.timeout.connect(self.run_project_search)

        self._autosave_timer = QTimer(self)
        self._autosave_timer.setInterval(60_000)
        self._autosave_timer.timeout.connect(self._autosave)
        self._autosave_timer.start()

        self._ui_sync_timer = QTimer(self)
        self._ui_sync_timer.setSingleShot(True)
        self._ui_sync_timer.setInterval(60)
        self._ui_sync_timer.timeout.connect(self._flush_sync_updates)

        central = QWidget()
        self.setCentralWidget(central)
        main_layout = QVBoxLayout(central)
        main_layout.setContentsMargins(10, 8, 10, 6)
        main_layout.setSpacing(8)

        top_bar = QHBoxLayout()
        top_bar.setSpacing(6)

        self.search_input = QLineEdit()
        self.search_input.setPlaceholderText("Sök i textflikar, tavlor, bilder och taggar...")
        self.search_input.textChanged.connect(lambda _t: self._search_timer.start())
        self.search_input.returnPressed.connect(self._search_now)
        top_bar.addWidget(self.search_input)

        self.btn_clear_search = QPushButton("Rensa")
        self.btn_clear_search.clicked.connect(self.clear_search)
        top_bar.addWidget(self.btn_clear_search)

        self.search_status_label = QLabel("")
        self.search_status_label.setStyleSheet("color: #8f97a8; font-size: 12px; padding: 0 4px;")
        top_bar.addWidget(self.search_status_label)

        _add_separator(top_bar)

        self.btn_new_doc_tab = QPushButton("+ Ny textflik")
        self.btn_new_doc_tab.clicked.connect(lambda: self.add_editor_tab(switch_to=True))
        top_bar.addWidget(self.btn_new_doc_tab)

        self.btn_new_board_tab = QPushButton("+ Ny tavla")
        self.btn_new_board_tab.clicked.connect(lambda: self.add_board_tab(switch_to=True))
        top_bar.addWidget(self.btn_new_board_tab)

        self.btn_new_pdf_tab = QPushButton("+ Ny PDF-flik")
        self.btn_new_pdf_tab.clicked.connect(self.new_pdf_tab)
        top_bar.addWidget(self.btn_new_pdf_tab)

        self.btn_focus_mode = QPushButton("Fokusläge")
        self.btn_focus_mode.setCheckable(True)
        self.btn_focus_mode.setToolTip("Fokusläge: dölj allt utom arbetsytan (F11 eller Ctrl+\\)")
        self.btn_focus_mode.toggled.connect(self.toggle_focus_mode)

        top_bar.setContentsMargins(0, 0, 0, 0)
        self.top_bar_host = QWidget()
        self.top_bar_host.setLayout(top_bar)
        top_row = QHBoxLayout()                    # knappen "Fokusläge" syns även när resten av raden är dold
        top_row.setContentsMargins(0, 0, 0, 0)
        top_row.addWidget(self.top_bar_host, 1)
        top_row.addStretch(0)
        top_row.addWidget(self.btn_focus_mode)
        main_layout.addLayout(top_row)

        self.search_popup = QListWidget(self)
        self.search_popup.setWindowFlags(Qt.WindowType.ToolTip | Qt.WindowType.FramelessWindowHint)
        self.search_popup.setMaximumHeight(220)
        self.search_popup.hide()
        self.search_popup.itemClicked.connect(self.on_search_result_clicked)

        self.splitter = QSplitter(Qt.Orientation.Horizontal)
        main_layout.addWidget(self.splitter)

        self.tree_panel = QWidget()
        tree_layout = QVBoxLayout(self.tree_panel)
        tree_layout.setContentsMargins(0, 0, 4, 0)
        tree_layout.setSpacing(6)

        tree_header = QHBoxLayout()
        tree_label = QLabel("PROJEKT")
        tree_label.setStyleSheet("font-weight: 600; font-size: 11px; letter-spacing: 0.6px; color: #8f97a8;")
        tree_header.addWidget(tree_label)
        tree_header.addStretch()

        btn_new_cat = QPushButton("+ Kategori")
        btn_new_cat.setToolTip("Skapa en egen kategori som kan innehålla textdokument, tavlor och PDF:er")
        btn_new_cat.clicked.connect(lambda: self.new_category())
        tree_header.addWidget(btn_new_cat)

        self.btn_inbox = QPushButton("Inkorg")
        self.btn_inbox.setToolTip("Öppna/dölj inkorgen – dumpa idéer och sortera dem senare (Ctrl+Skift+I)")
        self.btn_inbox.setCheckable(True)
        self.btn_inbox.clicked.connect(lambda checked: self.set_inbox_visible(checked))
        tree_header.addWidget(self.btn_inbox)

        btn_refresh_tree = QPushButton("Uppdatera")
        btn_refresh_tree.setToolTip("Uppdatera projektträdet")
        btn_refresh_tree.clicked.connect(self.refresh_nav_tree)
        tree_header.addWidget(btn_refresh_tree)
        tree_layout.addLayout(tree_header)

        self.nav_tree = ProjectTree()
        self.nav_tree.setHeaderHidden(True)
        self.nav_tree.setExpandsOnDoubleClick(False)
        self.nav_tree.dropped.connect(self._on_tree_drop)
        self.nav_tree.categoryMoved.connect(self._on_tree_category_moved)
        self.nav_tree.category_drop_ok = self._category_drop_ok
        self.nav_tree.reordered.connect(self._on_tree_reorder)
        self.nav_tree.moveRequested.connect(self._on_tree_move_requested)
        self.nav_tree.deleteRequested.connect(self._on_tree_delete_requested)
        self.nav_tree.setMinimumWidth(210)
        self.nav_tree.itemClicked.connect(self.on_tree_item_clicked)
        self.nav_tree.itemDoubleClicked.connect(self.on_tree_item_double_clicked)
        self.nav_tree.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.nav_tree.customContextMenuRequested.connect(self.on_tree_context_menu)
        tree_layout.addWidget(self.nav_tree)

        self.splitter.addWidget(self.tree_panel)

        self.tabs = WriterTabWidget()
        self.tabs.setTabsClosable(True)
        self.tabs.setMovable(True)
        self.tabs.tabCloseRequested.connect(self.on_tab_close_requested)
        self.tabs.tabBar().tabMoved.connect(lambda *_: self._mark_dirty())
        self.splitter.addWidget(self.tabs)

        self.inbox_panel = InboxPanel()
        self.inbox_panel.setMinimumWidth(260)
        self.tabs.setMinimumWidth(360)           # mittenpanelen får aldrig hindra att inkorgen/trädet dras bredare
        self.inbox_panel.hide()
        self.inbox_panel.changed.connect(self._on_inbox_changed)
        self.inbox_panel.closeRequested.connect(lambda: self.set_inbox_visible(False))
        self.inbox_panel.targets_cb = self._inbox_targets
        self.inbox_panel.send_cb = self._inbox_send
        self.inbox_panel.define_tag_cb = lambda name: self.add_defined_tags([name])
        self.splitter.addWidget(self.inbox_panel)
        self.splitter.setStretchFactor(0, 0)
        self.splitter.setStretchFactor(1, 1)
        self.splitter.setStretchFactor(2, 0)
        self.splitter.setCollapsible(1, False)

        self.splitter.setSizes([235, 1145, 0])

        self.tag_tab = TagOverviewTab(lambda: self.editor_tabs, lambda: self.board_tabs, lambda: self.pdf_tabs)
        self.tabs.addTab(self.tag_tab, "Taggöversikt")

        self.tag_tab.get_note_cb = lambda t: self.tag_notes.get(t, "")
        self.tag_tab.set_note_cb = self._set_tag_note
        self.tag_tab.get_defined_cb = lambda: set(self.defined_tags)
        self.tag_tab.get_inbox_cb = lambda: self.inbox_panel.tagged_items()
        self.tag_tab.jumpToInbox.connect(self._show_inbox_entry)
        self.tag_tab.add_defined_cb = self.add_defined_tags
        self.tag_tab.manageRequested.connect(self.open_tag_manager)
        global _PROJECT_TAGS_PROVIDER
        _PROJECT_TAGS_PROVIDER = self.all_project_tags
        self.tag_tab.jumpToEditor.connect(self.go_to_editor_match_widget)
        self.tag_tab.jumpToBoard.connect(self.go_to_board_match_widget)
        self.tag_tab.jumpToPdf.connect(self.go_to_pdf_match_widget)
        self.tabs.currentChanged.connect(self.on_tab_changed)

        self.status_bar = CalmStatusBar()
        self.setStatusBar(self.status_bar)
        self.status_left = QLabel("")
        self.status_right = QLabel("")
        self.status_bar.addWidget(self.status_left)
        self.status_bar.addPermanentWidget(self.status_right)

        self.link_mgr = LinkManager(self)
        self._loading_state = True
        self.add_editor_tab("Kapitel 1", switch_to=True)
        self.add_board_tab("Tavla 1", switch_to=False)
        self._apply_ui_state(None)
        self.tabs.setCurrentIndex(0)
        self._loading_state = False

        self.refresh_nav_tree()
        self._update_window_title()
        self._update_status_bar()

        tag_idx = self.tabs.indexOf(self.tag_tab)
        if self.tabs.tabBar().tabButton(tag_idx, self.tabs.tabBar().ButtonPosition.RightSide):
            self.tabs.tabBar().tabButton(tag_idx, self.tabs.tabBar().ButtonPosition.RightSide).hide()
        if self.tabs.tabBar().tabButton(tag_idx, self.tabs.tabBar().ButtonPosition.LeftSide):
            self.tabs.tabBar().tabButton(tag_idx, self.tabs.tabBar().ButtonPosition.LeftSide).hide()

        find_shortcut = QShortcut(QKeySequence("Ctrl+F"), self)
        find_shortcut.activated.connect(self.focus_search)

        focus_shortcut = QShortcut(QKeySequence("Ctrl+\\"), self)
        focus_shortcut.activated.connect(lambda: self.btn_focus_mode.toggle())

        self.create_menu()
        self._init_chrome()
        QTimer.singleShot(400, self._offer_recovery)
        QTimer.singleShot(1200, lambda: threading.Thread(target=_load_mathtext, daemon=True).start())

    def _schedule_sync(self):
        if not self._ui_sync_timer.isActive():
            self._ui_sync_timer.start()

    def _flush_sync_updates(self):
        self._update_status_bar()
        self.refresh_nav_tree()

    def _mark_dirty(self):
        if self._loading_state:
            return
        self.has_unsaved_changes = True
        self._dirty_rev += 1
        self._update_window_title()
        self._schedule_sync()

    def _mark_clean(self):
        self._ui_sync_timer.stop()
        self.has_unsaved_changes = False
        self._update_window_title()
        self._update_status_bar()

    def _update_window_title(self):
        proj_name = self.current_project_path if self.current_project_path else "Namnlöst projekt"
        dirty_mark = " *" if self.has_unsaved_changes else ""
        self.setWindowTitle(f"{self.APP_TITLE} — {proj_name}{dirty_mark}")

    def _update_status_bar(self):
        current = self.tabs.currentWidget()
        if isinstance(current, EditorTab):
            words, chars = current.get_stats()
            self.status_left.setText(f"Dokument: {current.doc_title}")
            goal = ""
            if current.word_goal:
                goal = f" · Mål {current.word_goal} ord ({min(999, int(words * 100 / current.word_goal))} %)"
            self.status_right.setText(f"{words} ord · {chars} tecken{goal}")
        elif isinstance(current, BoardTab):
            cards = current.get_card_count()
            zoom_pct = int(round(current.view._zoom * 100))
            snap_txt = " · Rutnät PÅ" if current.view.snap_to_grid else ""
            self.status_left.setText(f"Anslagstavla: {current.board_title}")
            self.status_right.setText(f"{cards} kort · Zoom {zoom_pct} %{snap_txt}")
        elif isinstance(current, PdfTab):
            self.status_left.setText(f"PDF: {current.doc_title}")
            if current.has_document():
                zoom_pct = int(round(current.view.zoom * 100))
                self.status_right.setText(
                    f"Sida {current.current_page + 1} / {current.page_count()} · Zoom {zoom_pct} %"
                )
            else:
                self.status_right.setText("Ingen PDF öppen")
        else:
            self.status_left.setText("Taggöversikt")
            self.status_right.setText(
                f"{len(self.editor_tabs)} dokument · {len(self.board_tabs)} tavlor · {len(self.pdf_tabs)} PDF"
            )

    # ---------- Distraktionsfrihet: fokusläge, lugnt gränssnitt, skrivro ----------
    SETTINGS_ORG = "CompleteWriterPro"
    SETTINGS_APP = "CompleteWriterPro"
    CALM_IDLE_S = 2.0              # så länge efter sista musrörelsen verktygsraderna syns i lugnt läge

    def _ui_settings(self) -> QSettings:
        return QSettings(self.SETTINGS_ORG, self.SETTINGS_APP)

    def _init_chrome(self):
        st = self._ui_settings()
        self.calm_ui = st.value("ui/calm", False, type=bool)
        self.quiet_writing = st.value("ui/quiet", False, type=bool)
        self.focus_on = False
        self._peek = False
        self._saved_inbox = False
        self._saved_margins = None
        self._last_cursor = QPoint(-1, -1)
        self._last_move_t = time.monotonic()
        self._reveal_until = time.monotonic() + 2.5
        self._chrome_timer = QTimer(self)
        self._chrome_timer.setInterval(150)
        self._chrome_timer.timeout.connect(self._chrome_tick)
        self.focus_hint = QLabel("", self)
        self.focus_hint.setStyleSheet(
            "background: rgba(20,22,27,215); color: #cfd5e0; border: 1px solid #3a4150; border-radius: 6px; padding: 6px 12px;")
        self.focus_hint.hide()
        self._focus_hint_timer = QTimer(self)
        self._focus_hint_timer.setSingleShot(True)
        self._focus_hint_timer.timeout.connect(self.focus_hint.hide)
        for seq, delta in (("Ctrl+Tab", 1), ("Ctrl+Shift+Tab", -1)):          # flikfältet kan vara dolt
            sc = QShortcut(QKeySequence(seq), self)
            sc.activated.connect(lambda d=delta: self.cycle_tab(d))
        self.tabs.currentChanged.connect(self._chrome_on_tab_changed)
        self.status_bar.calm = self.calm_ui
        for ed in self.editor_tabs:
            ed.set_quiet(self.quiet_writing)
        self._sync_view_actions()
        self._chrome_update_timer()
        self._chrome_apply()

    def cycle_tab(self, delta: int):
        n = self.tabs.count()
        if n > 1:
            self.tabs.setCurrentIndex((self.tabs.currentIndex() + delta) % n)

    def _chrome_update_timer(self):
        if self.focus_on or self.calm_ui:
            if not self._chrome_timer.isActive():
                self._chrome_timer.start()
        else:
            self._chrome_timer.stop()

    def _chrome_on_tab_changed(self, _i: int):
        self._reveal_until = time.monotonic() + 2.5
        QTimer.singleShot(0, self._chrome_apply)

    @staticmethod
    def _chrome_rows(tab) -> list:
        if tab is None:
            return []
        rows = getattr(tab, "_cw_rows", None)
        if rows is None:
            rows = [w for w in tab.findChildren(QWidget) if w.property("cwChrome")]
            tab._cw_rows = rows
        return rows

    @staticmethod
    def _set_row_state(row, state: str):
        """'show' = synlig, 'fade' = genomskinlig men kvar på plats (inget hoppar), 'hide' = borta."""
        if getattr(row, "_cw_state", "show") == state:
            return
        row._cw_state = state
        if state == "hide":
            row.setVisible(False)
            return
        row.setVisible(True)
        fx = row.graphicsEffect()
        if not isinstance(fx, QGraphicsOpacityEffect):
            fx = QGraphicsOpacityEffect(row)
            fx.setOpacity(1.0)
            row.setGraphicsEffect(fx)
        target = 0.0 if state == "fade" else 1.0
        row.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, state == "fade")
        anim = QPropertyAnimation(fx, b"opacity", row)
        anim.setDuration(160)
        anim.setStartValue(fx.opacity())
        anim.setEndValue(target)

        def done(r=row, t=target):
            if t >= 1.0 and getattr(r, "_cw_state", "") == "show":
                r.setGraphicsEffect(None)                # inga onödiga effekter när allt visas som vanligt
        anim.finished.connect(done)
        row._cw_anim = anim
        anim.start()

    def _chrome_has_focus(self) -> bool:
        w = QApplication.focusWidget()
        while w is not None:
            if w.property("cwChrome"):
                return True
            w = w.parentWidget()
        return False

    def _chrome_zone_bottom(self) -> int:
        cur = self.tabs.currentWidget()
        bottoms = [r.mapToGlobal(QPoint(0, r.height())).y() for r in self._chrome_rows(cur) if r.isVisible()]
        bottoms.append(self.tabs.tabBar().mapToGlobal(QPoint(0, self.tabs.tabBar().height())).y())
        return max(bottoms)

    def _calm_active(self) -> bool:
        now = time.monotonic()
        if now < self._reveal_until or self._chrome_has_focus():
            return True
        if QApplication.activePopupWidget() is not None or QApplication.activeModalWidget() is not None:
            return True
        pos = QCursor.pos()
        tl = self.tabs.mapToGlobal(QPoint(0, 0))
        in_zone = (tl.x() <= pos.x() <= tl.x() + self.tabs.width()
                   and tl.y() <= pos.y() <= self._chrome_zone_bottom() + 40)
        return in_zone and (now - self._last_move_t) < self.CALM_IDLE_S

    def _chrome_tick(self):
        pos = QCursor.pos()
        now = time.monotonic()
        if pos != self._last_cursor:
            self._last_cursor = QPoint(pos)
            self._last_move_t = now
        if self.focus_on:
            inside = self.frameGeometry().contains(pos)
            at_top = inside and pos.y() - self.frameGeometry().top() <= 8
            near = inside and self._peek and pos.y() <= self._chrome_zone_bottom() + 30
            want = at_top or near or self._chrome_has_focus() or QApplication.activePopupWidget() is not None
            if want != self._peek:
                self._peek = want
                self.tabs.tabBar().setVisible(want)
        self._chrome_apply()

    def _chrome_apply(self):
        cur = self.tabs.currentWidget()
        if self.focus_on:
            mode = "show" if self._peek else "hide"
        elif self.calm_ui:
            mode = "show" if self._calm_active() else "fade"
        else:
            mode = "show"
        for i in range(self.tabs.count()):
            w = self.tabs.widget(i)
            m = mode if w is cur else ("hide" if self.focus_on else "show")
            for row in self._chrome_rows(w):
                self._set_row_state(row, m)

    def toggle_focus_mode(self, enabled: bool):
        enabled = bool(enabled)
        if enabled == self.focus_on:
            return
        self.focus_on = enabled
        self._peek = False
        lay = self.centralWidget().layout()
        if enabled:
            self._saved_inbox = self.inbox_panel.isVisible()
            self._saved_margins = lay.contentsMargins()
            self.tree_panel.hide()
            self.inbox_panel.hide()
            self.top_bar_host.hide()
            self.tabs.tabBar().hide()
            self.status_bar.hide()
            self.menuBar().setMaximumHeight(0)       # menyns genvägar fungerar kvar
            self.btn_focus_mode.setText("Avsluta fokusläge")
            lay.setContentsMargins(4, 2, 4, 2)
        else:
            self.tree_panel.show()
            self.top_bar_host.show()
            self.tabs.tabBar().show()
            self.status_bar.show()
            self.menuBar().setMaximumHeight(16777215)
            self.btn_focus_mode.setText("Fokusläge")
            if self._saved_margins is not None:
                lay.setContentsMargins(self._saved_margins)
            if self._saved_inbox:
                self.inbox_panel.show()
        for btn_obj, setter in ((self.btn_focus_mode, "setChecked"), (self.act_focus, "setChecked")):
            btn_obj.blockSignals(True)
            getattr(btn_obj, setter)(enabled)
            btn_obj.blockSignals(False)
        self._chrome_update_timer()
        self._chrome_apply()
        if enabled:
            self.focus_hint.setText("Fokusläge – F11 avslutar. För musen mot överkanten för att visa verktygen.")
            self.focus_hint.adjustSize()
            self.focus_hint.move((self.width() - self.focus_hint.width()) // 2, self.height() - self.focus_hint.height() - 24)
            self.focus_hint.show()
            self.focus_hint.raise_()
            self._focus_hint_timer.start(3500)
        else:
            self.focus_hint.hide()

    def set_calm_ui(self, on: bool):
        self.calm_ui = bool(on)
        self.status_bar.calm = self.calm_ui
        self._ui_settings().setValue("ui/calm", self.calm_ui)
        self._reveal_until = time.monotonic() + 2.5
        self._chrome_update_timer()
        self._chrome_apply()
        self._sync_view_actions()

    def set_quiet_writing(self, on: bool):
        self.quiet_writing = bool(on)
        self._ui_settings().setValue("ui/quiet", self.quiet_writing)
        for ed in self.editor_tabs:
            ed.set_quiet(self.quiet_writing)
        self._sync_view_actions()

    def _sync_view_actions(self):
        for act, val in ((getattr(self, "act_calm", None), self.calm_ui),
                         (getattr(self, "act_quiet", None), self.quiet_writing)):
            if act is not None:
                act.blockSignals(True)
                act.setChecked(val)
                act.blockSignals(False)

    def _on_editor_changed(self, editor_tab: EditorTab):
        if self._loading_state:
            return
        self.has_unsaved_changes = True
        self._dirty_rev += 1
        self._update_window_title()
        self._schedule_sync()

    def _on_board_changed(self, board_tab: BoardTab):
        if self._loading_state:
            return
        self.has_unsaved_changes = True
        self._dirty_rev += 1
        self._update_window_title()
        self._schedule_sync()

    def _on_pdf_changed(self, pdf_tab: PdfTab):
        if self._loading_state:
            return
        self.has_unsaved_changes = True
        self._dirty_rev += 1
        self._update_window_title()
        self._schedule_sync()

    # ---------- Kategorier ----------
    @staticmethod
    def _uid_of(widget) -> str | None:
        return getattr(widget, "uid", None)

    def _all_doc_widgets(self) -> list:
        return list(self.editor_tabs) + list(self.board_tabs) + list(self.pdf_tabs)

    def _widget_by_uid(self, uid: str):
        for w in self._all_doc_widgets():
            if getattr(w, "uid", None) == uid:
                return w
        return None

    def _category_by_id(self, cid: str) -> dict | None:
        for c in self.categories:
            if c["id"] == cid:
                return c
        return None

    def _categories_of(self, widget) -> list[dict]:
        uid = self._uid_of(widget)
        return [c for c in self.categories if uid in c["members"]]

    def subcategories_of(self, cid: str | None) -> list[dict]:
        return [c for c in self.categories if (c.get("parent") or None) == cid]

    def category_descendants(self, cid: str) -> set[str]:
        out, todo = set(), [cid]
        while todo:
            cur = todo.pop()
            for c in self.subcategories_of(cur):
                if c["id"] not in out:
                    out.add(c["id"])
                    todo.append(c["id"])
        return out

    def category_path(self, cid: str) -> str:
        names, seen, cur = [], set(), self._category_by_id(cid)
        while cur is not None and cur["id"] not in seen:
            seen.add(cur["id"])
            names.append(cur["name"])
            cur = self._category_by_id(cur.get("parent")) if cur.get("parent") else None
        return " › ".join(reversed(names))

    def category_order(self) -> list[dict]:
        """Alla kategorier i trädordning (överkategori före sina underkategorier)."""
        out = []

        def walk(parent):
            for c in self.subcategories_of(parent):
                out.append(c)
                walk(c["id"])
        walk(None)
        return out

    def new_subcategory(self, parent_cid: str, name: str | None = None) -> str | None:
        parent = self._category_by_id(parent_cid)
        if parent is None:
            return None
        if name is None:
            name, ok = QInputDialog.getText(self, "Ny underkategori", f"Namn på underkategorin i «{parent['name']}»:",
                                            text=f"Underkategori {len(self.subcategories_of(parent_cid)) + 1}")
            if not ok or not name.strip():
                return None
        cid = self.new_category(name.strip(), parent=parent_cid)
        self._tree_expanded[self._cat_key(parent_cid)] = True
        self.refresh_nav_tree()
        return cid

    def move_category(self, cid: str, new_parent: str | None) -> bool:
        """Flyttar en kategori (med innehåll och underkategorier) under en annan, eller till översta nivån."""
        cat = self._category_by_id(cid)
        if cat is None or (new_parent is not None and self._category_by_id(new_parent) is None):
            return False
        if new_parent == cid or (new_parent is not None and new_parent in self.category_descendants(cid)):
            return False                                         # en kategori kan inte läggas under sig själv
        if (cat.get("parent") or None) == new_parent:
            return False
        cat["parent"] = new_parent
        self._mark_dirty()
        self.refresh_nav_tree()
        return True

    def _cat_key(self, cid: str) -> str:
        """Trädets nyckel för kategorin (följer överkategorierna, så öppet/stängt kommer ihåg per plats)."""
        chain, seen, cur = [], set(), self._category_by_id(cid)
        while cur is not None and cur["id"] not in seen:
            seen.add(cur["id"])
            chain.append("cat:" + cur["id"])
            cur = self._category_by_id(cur.get("parent")) if cur.get("parent") else None
        return "/".join(reversed(chain))

    def new_category(self, name: str | None = None, widget=None, parent: str | None = None) -> str | None:
        if name is None:
            name, ok = QInputDialog.getText(self, "Ny kategori", "Namn på kategorin:",
                                            text=f"Kategori {len(self.categories) + 1}")
            if not ok or not name.strip():
                return None
        cat = {"id": str(uuid.uuid4()), "name": name.strip(), "members": [], "parent": parent}
        if widget is not None and self._uid_of(widget):
            cat["members"].append(self._uid_of(widget))
        self.categories.append(cat)
        self._mark_dirty()
        self.refresh_nav_tree()
        return cat["id"]

    def rename_category(self, cid: str):
        cat = self._category_by_id(cid)
        if not cat:
            return
        name, ok = QInputDialog.getText(self, "Byt namn på kategori", "Nytt namn:", text=cat["name"])
        if ok and name.strip():
            cat["name"] = name.strip()
            self._mark_dirty()
            self.refresh_nav_tree()

    def delete_category(self, cid: str):
        cat = self._category_by_id(cid)
        if not cat:
            return
        subs = self.subcategories_of(cid)
        extra = (f"\n\nUnderkategorierna ({len(subs)} st) flyttas upp en nivå." if subs else "")
        reply = QMessageBox.question(
            self, "Ta bort kategori",
            f"Ta bort kategorin \"{cat['name']}\"?\n\nDokumenten, tavlorna och PDF:erna i den påverkas inte – "
            f"de visas bara inte längre i kategorin.{extra}",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No)
        if reply != QMessageBox.StandardButton.Yes:
            return
        self._tree_expanded.pop(self._cat_key(cid), None)
        for sub in subs:
            sub["parent"] = cat.get("parent") or None
        self.categories.remove(cat)
        self._mark_dirty()
        self.refresh_nav_tree()

    def add_to_category(self, widget, cid: str):
        cat = self._category_by_id(cid)
        uid = self._uid_of(widget)
        if cat and uid and uid not in cat["members"]:
            cat["members"].append(uid)
            self._mark_dirty()
            self.refresh_nav_tree()

    def remove_from_category(self, widget, cid: str):
        cat = self._category_by_id(cid)
        uid = self._uid_of(widget)
        if cat and uid in cat["members"]:
            cat["members"].remove(uid)
            self._mark_dirty()
            self.refresh_nav_tree()

    def _container_seq(self, container):
        """(lista, nyckelfunktion) för gruppen som ett trädobjekt ligger i: en kategori eller en standardgrupp."""
        if isinstance(container, tuple) and container and container[0] == "cat":
            cat = self._category_by_id(container[1])
            return (cat["members"], self._uid_of) if cat else (None, None)
        by_key = {"def:docs": self.editor_tabs, "def:boards": self.board_tabs, "def:pdfs": self.pdf_tabs}
        if isinstance(container, str) and container in by_key:
            return by_key[container], (lambda w: w)
        return None, None

    def reorder_in_container(self, container, moved, anchor=None, before: bool = True, delta: int = 0) -> bool:
        """Ändrar ordningen i en kategori/grupp. Antingen 'moved' före/efter 'anchor', eller ett steg (delta)."""
        seq, key = self._container_seq(container)
        if seq is None:
            return False
        km = key(moved)
        if km not in seq:
            return False
        if anchor is not None:
            ka = key(anchor)
            if ka not in seq or ka == km:
                return False
            old = list(seq)
            seq.remove(km)
            idx = seq.index(ka)
            seq.insert(idx if before else idx + 1, km)
            changed = seq != old
        else:
            i = seq.index(km)
            j = i + (-1 if delta < 0 else 1)
            if not 0 <= j < len(seq):
                return False
            seq[i], seq[j] = seq[j], seq[i]
            changed = True
        if changed:
            self.refresh_nav_tree()
            self._mark_dirty()
        return changed

    def _on_tree_reorder(self, src_payload, target_payload, before, container):
        if not (src_payload and target_payload and src_payload[0] == "widget" and target_payload[0] == "widget"):
            return
        moved, anchor = src_payload[1], target_payload[1]
        QTimer.singleShot(0, lambda: self.reorder_in_container(container, moved, anchor, before))

    def _on_tree_move_requested(self, item, delta):
        payload = item.data(0, Qt.ItemDataRole.UserRole)
        parent = item.parent()
        if not (payload and payload[0] == "widget" and parent is not None):
            return
        container = parent.data(0, Qt.ItemDataRole.UserRole) or parent.data(0, Qt.ItemDataRole.UserRole + 1)
        self.reorder_in_container(container, payload[1], delta=delta)

    def _category_drop_ok(self, cid: str, new_parent) -> bool:
        cat = self._category_by_id(cid)
        if cat is None:
            return False
        if new_parent is not None and (new_parent == cid or new_parent in self.category_descendants(cid)):
            return False
        return (cat.get("parent") or None) != new_parent

    def _on_tree_category_moved(self, cid: str, new_parent):
        QTimer.singleShot(0, lambda: self._category_drop_ok(cid, new_parent) and self.move_category(cid, new_parent))

    def _on_tree_drop(self, src_payload, target_payload):
        if not src_payload or src_payload[0] != "widget" or not target_payload or target_payload[0] != "cat":
            return
        widget = src_payload[1]
        cid = target_payload[1]
        QTimer.singleShot(0, lambda: widget in self._all_doc_widgets() and self.add_to_category(widget, cid))

    def _on_tree_delete_requested(self, item):
        payload = item.data(0, Qt.ItemDataRole.UserRole)
        if not payload:
            return
        if payload[0] == "widget" and isinstance(payload[1], (EditorTab, BoardTab, PdfTab)):
            self.delete_tab_widget(payload[1])
        elif payload[0] == "cat":
            self.delete_category(payload[1])

    # ---------- Projektträd ----------
    def _tree_state_key(self, item: QTreeWidgetItem) -> str:
        return item.data(0, Qt.ItemDataRole.UserRole + 1) or ""

    def _capture_tree_state(self):
        def walk(it):
            key = self._tree_state_key(it)
            if key:
                self._tree_expanded[key] = it.isExpanded()
            for i in range(it.childCount()):
                walk(it.child(i))
        for i in range(self.nav_tree.topLevelItemCount()):
            walk(self.nav_tree.topLevelItem(i))
        cur = self.nav_tree.currentItem()
        sel_key = self._tree_state_key(cur) if cur else ""
        return sel_key, self.nav_tree.verticalScrollBar().value(), self.nav_tree.horizontalScrollBar().value()

    def _make_widget_item(self, w, parent_key: str, with_headings: bool) -> QTreeWidgetItem:
        if isinstance(w, EditorTab):
            words, _ = w.get_stats()
            goal = f" / {w.word_goal}" if w.word_goal else ""
            label = f"{w.doc_title}  ({words}{goal} ord)"
        elif isinstance(w, BoardTab):
            label = f"{w.board_title}  ({w.get_card_count()})"
        else:
            n_pages = w.page_count()
            info = "tom" if n_pages == 0 else (f"{n_pages} sida" if n_pages == 1 else f"{n_pages} sidor")
            label = f"{w.doc_title}  ({info})"
        is_open = self.tabs.indexOf(w) >= 0
        kind_prefix = {EditorTab: "Text", BoardTab: "Tavla", PdfTab: "PDF"}[type(w)]
        child = QTreeWidgetItem([label])
        child.setData(0, Qt.ItemDataRole.UserRole, ("widget", w))
        child.setData(0, Qt.ItemDataRole.UserRole + 1, f"{parent_key}/w:{self._uid_of(w)}")
        if not is_open:
            child.setForeground(0, QBrush(QColor("#6b7384")))
            child.setToolTip(0, f"{kind_prefix} – stängd flik. Klicka för att öppna den igen.")
        else:
            child.setToolTip(0, f"{kind_prefix} – öppen flik")
        cats = self._categories_of(w)
        if cats:
            child.setToolTip(0, child.toolTip(0) + "\nKategorier: " + ", ".join(c["name"] for c in cats))
        if with_headings and isinstance(w, EditorTab):
            for lvl, text, pos in w.get_headings():
                h_item = QTreeWidgetItem([("   " * (lvl - 1)) + text[:60]])
                h_item.setData(0, Qt.ItemDataRole.UserRole, ("heading", w, pos))
                h_item.setForeground(0, QBrush(QColor("#9aa7bd")))
                h_item.setFlags(h_item.flags() & ~Qt.ItemFlag.ItemIsDragEnabled)
                child.addChild(h_item)
        return child

    def refresh_nav_tree(self):
        sel_key, vscroll, hscroll = self._capture_tree_state()
        self.nav_tree.setUpdatesEnabled(False)
        self.nav_tree.blockSignals(True)
        try:
            self.nav_tree.clear()
            all_roots: list[QTreeWidgetItem] = []

            # --- Egna kategorier (med underkategorier) ---
            def add_category(cat, parent_item, parent_key, depth):
                key = (parent_key + "/" if parent_key else "") + "cat:" + cat["id"]
                node = QTreeWidgetItem([f"{cat['name']}"])
                node.setData(0, Qt.ItemDataRole.UserRole, ("cat", cat["id"]))
                node.setData(0, Qt.ItemDataRole.UserRole + 1, key)
                node.setForeground(0, QBrush(QColor("#c9a85c" if depth == 0 else "#b89d6a")))
                f = node.font(0)
                f.setBold(True)
                node.setFont(0, f)
                if parent_item is None:
                    self.nav_tree.addTopLevelItem(node)
                else:
                    parent_item.addChild(node)
                members = [self._widget_by_uid(u) for u in cat["members"]]
                members = [w for w in members if w is not None]
                subs = self.subcategories_of(cat["id"])
                label = f"{cat['name']}  ({len(members)})"
                if subs:
                    label += f" · {len(subs)} undermapp" + ("ar" if len(subs) != 1 else "")
                node.setText(0, label)
                for sub in subs:
                    add_category(sub, node, key, depth + 1)
                for w in members:
                    node.addChild(self._make_widget_item(w, key, with_headings=True))
                return node

            for cat in self.subcategories_of(None):
                all_roots.append(add_category(cat, None, "", 0))

            # --- Standardgrupper: bara objekt utan egen kategori ---
            defaults = [
                ("def:docs", "Textdokument", self.editor_tabs),
                ("def:boards", "Anslagstavlor", self.board_tabs),
                ("def:pdfs", "PDF-dokument", self.pdf_tabs),
            ]
            for key, title, widgets in defaults:
                root = QTreeWidgetItem([title])
                root.setData(0, Qt.ItemDataRole.UserRole + 1, key)
                root.setFlags(root.flags() & ~Qt.ItemFlag.ItemIsDragEnabled)
                self.nav_tree.addTopLevelItem(root)
                all_roots.append(root)
                for w in widgets:
                    root.addChild(self._make_widget_item(w, key, with_headings=True))

            tags_root = QTreeWidgetItem(["Taggöversikt"])
            tags_root.setData(0, Qt.ItemDataRole.UserRole, ("widget", self.tag_tab))
            tags_root.setData(0, Qt.ItemDataRole.UserRole + 1, "def:tags")
            tags_root.setFlags(tags_root.flags() & ~Qt.ItemFlag.ItemIsDragEnabled)
            self.nav_tree.addTopLevelItem(tags_root)
            all_roots.append(tags_root)

            all_tags = set()
            for ed in self.editor_tabs:
                for seg in ed.get_all_tagged_segments():
                    all_tags.update(seg["tags"])
            for bt in self.board_tabs:
                for b_item in bt.get_all_tagged_items():
                    all_tags.update(b_item["tags"])
            for pt in self.pdf_tabs:
                for p_item in pt.get_all_tagged_segments():
                    all_tags.update(p_item["tags"])
            all_tags.update(self.inbox_panel.all_tags())

            for tag in sorted(all_tags, key=str.lower):
                t_item = QTreeWidgetItem([f"#{tag}"])
                t_item.setForeground(0, QBrush(get_tag_color(tag)))
                t_item.setData(0, Qt.ItemDataRole.UserRole, ("tag", tag))
                t_item.setFlags(t_item.flags() & ~Qt.ItemFlag.ItemIsDragEnabled)
                tags_root.addChild(t_item)

            # --- Återställ expansion, markering och rullning (efter att allt är inlagt) ---
            sel_item = None

            def restore(it):
                nonlocal sel_item
                key = self._tree_state_key(it)
                if key:
                    pl = it.data(0, Qt.ItemDataRole.UserRole)
                    default_open = key.startswith("def:") or bool(pl and pl[0] == "cat")
                    it.setExpanded(self._tree_expanded.get(key, default_open))
                    if key == sel_key:
                        sel_item = it
                for i in range(it.childCount()):
                    restore(it.child(i))
            for r in all_roots:
                restore(r)
            if sel_item is not None:
                self.nav_tree.setCurrentItem(sel_item)
        finally:
            self.nav_tree.blockSignals(False)
            self.nav_tree.setUpdatesEnabled(True)
        self.nav_tree.verticalScrollBar().setValue(vscroll)
        self.nav_tree.horizontalScrollBar().setValue(hscroll)

    def _ensure_open(self, widget) -> None:
        """Öppnar en stängd flik längst till höger (om den inte redan är öppen)."""
        if widget is None or widget is self.tag_tab:
            return
        if self.tabs.indexOf(widget) >= 0:
            return
        if isinstance(widget, BoardTab):
            title = widget.board_title
        else:
            title = getattr(widget, "doc_title", "")
        self.tabs.insertTab(self.tabs.count(), widget, title)
        widget.show()
        self._mark_dirty()
        self.refresh_nav_tree()

    def on_tree_item_clicked(self, item: QTreeWidgetItem, _column: int):
        payload = item.data(0, Qt.ItemDataRole.UserRole)
        if not payload:
            return
        kind = payload[0]
        if kind == "widget":
            _, target_widget = payload
            if target_widget in (self.editor_tabs + self.board_tabs + self.pdf_tabs + [self.tag_tab]):
                self._ensure_open(target_widget)
                self.tabs.setCurrentWidget(target_widget)
        elif kind == "heading":
            _, ed_widget, pos = payload
            self.go_to_editor_match_widget(ed_widget, pos, 0)
        elif kind == "tag":
            _, tag_name = payload
            self.open_tag_overview(tag_name)

    def on_tree_item_double_clicked(self, item: QTreeWidgetItem, _column: int):
        payload = item.data(0, Qt.ItemDataRole.UserRole)
        if not payload:
            return
        if payload[0] == "widget":
            _, target_widget = payload
            if isinstance(target_widget, (EditorTab, BoardTab, PdfTab)):
                self.rename_tab_widget(target_widget)
        elif payload[0] == "cat":
            self.rename_category(payload[1])

    def on_tree_context_menu(self, pos: QPoint):
        item = self.nav_tree.itemAt(pos)
        menu = QMenu(self)
        global_pos = self.nav_tree.viewport().mapToGlobal(pos)
        payload = item.data(0, Qt.ItemDataRole.UserRole) if item else None

        if payload and payload[0] == "widget" and isinstance(payload[1], (EditorTab, BoardTab, PdfTab)):
            w = payload[1]
            is_open = self.tabs.indexOf(w) >= 0
            act_open = menu.addAction("Öppna" if not is_open else "Gå till fliken")
            act_close = menu.addAction("Stäng fliken (behåller innehållet)") if is_open else None
            act_rename = menu.addAction("Byt namn...")
            act_up = act_down = None
            container = None
            if item.parent() is not None:
                par = item.parent()
                container = par.data(0, Qt.ItemDataRole.UserRole) or par.data(0, Qt.ItemDataRole.UserRole + 1)
                seq, key = self._container_seq(container)
                if seq is not None and key(w) in seq:
                    i = seq.index(key(w))
                    act_up = menu.addAction("Flytta upp (Alt+↑)")
                    act_up.setEnabled(i > 0)
                    act_down = menu.addAction("Flytta ned (Alt+↓)")
                    act_down.setEnabled(i < len(seq) - 1)
            menu.addSeparator()
            cat_menu = menu.addMenu("Lägg till i kategori")
            cat_actions = {}
            member_of = {c["id"] for c in self._categories_of(w)}
            for c in self.category_order():
                a = cat_menu.addAction(self.category_path(c["id"]))
                a.setCheckable(True)
                a.setChecked(c["id"] in member_of)
                cat_actions[a] = c["id"]
            if self.categories:
                cat_menu.addSeparator()
            act_new_cat = cat_menu.addAction("Ny kategori...")
            act_remove_from = None
            parent = item.parent()
            parent_payload = parent.data(0, Qt.ItemDataRole.UserRole) if parent else None
            if parent_payload and parent_payload[0] == "cat":
                cat = self._category_by_id(parent_payload[1])
                if cat:
                    act_remove_from = menu.addAction(f"Ta bort från kategorin \"{cat['name']}\"")
            menu.addSeparator()
            act_delete = menu.addAction("Ta bort permanent...")
            chosen = menu.exec(global_pos)
            if chosen is None:
                return
            if chosen == act_open:
                self._ensure_open(w)
                self.tabs.setCurrentWidget(w)
            elif act_close is not None and chosen == act_close:
                self.on_tab_close_requested(self.tabs.indexOf(w))
            elif chosen == act_rename:
                self.rename_tab_widget(w)
            elif act_up is not None and chosen == act_up:
                self.reorder_in_container(container, w, delta=-1)
            elif act_down is not None and chosen == act_down:
                self.reorder_in_container(container, w, delta=1)
            elif chosen in cat_actions:
                cid = cat_actions[chosen]
                if cid in member_of:
                    self.remove_from_category(w, cid)
                else:
                    self.add_to_category(w, cid)
            elif chosen == act_new_cat:
                self.new_category(widget=w)
            elif act_remove_from is not None and chosen == act_remove_from:
                self.remove_from_category(w, parent_payload[1])
            elif chosen == act_delete:
                self.delete_tab_widget(w)
            return

        if payload and payload[0] == "cat":
            cid = payload[1]
            act_sub = menu.addAction("Ny underkategori...")
            act_rename = menu.addAction("Byt namn på kategori...")
            move_menu = menu.addMenu("Flytta kategorin till")
            move_actions = {}
            cat_now = self._category_by_id(cid)
            blocked = {cid} | self.category_descendants(cid)
            a_top = move_menu.addAction("Översta nivån (ingen överkategori)")
            a_top.setEnabled(bool(cat_now and cat_now.get("parent")))
            move_actions[a_top] = None
            for c in self.category_order():
                if c["id"] in blocked:
                    continue
                a = move_menu.addAction(self.category_path(c["id"]))
                a.setEnabled(bool(cat_now) and (cat_now.get("parent") or None) != c["id"])
                move_actions[a] = c["id"]
            act_delete = menu.addAction("Ta bort kategori (innehållet behålls)...")
            menu.addSeparator()
            act_new = menu.addAction("Ny kategori...")
            chosen = menu.exec(global_pos)
            if chosen is None:
                return
            if chosen == act_sub:
                self.new_subcategory(cid)
            elif chosen == act_rename:
                self.rename_category(cid)
            elif chosen in move_actions:
                self.move_category(cid, move_actions[chosen])
            elif chosen == act_delete:
                self.delete_category(cid)
            elif chosen == act_new:
                self.new_category()
            return

        act_new = menu.addAction("Ny kategori...")
        if menu.exec(global_pos) == act_new:
            self.new_category()

    def rename_tab_widget(self, tab_widget):
        current_title = tab_widget.board_title if isinstance(tab_widget, BoardTab) else tab_widget.doc_title
        new_name, ok = QInputDialog.getText(self, "Byt namn", "Nytt namn:", text=current_title)
        if not ok or not new_name.strip():
            return
        clean = new_name.strip()
        idx = self.tabs.indexOf(tab_widget)
        if isinstance(tab_widget, (EditorTab, PdfTab)):
            tab_widget.doc_title = clean
            if idx >= 0:
                self.tabs.setTabText(idx, clean)
        elif isinstance(tab_widget, BoardTab):
            tab_widget.board_title = clean
            if idx >= 0:
                self.tabs.setTabText(idx, clean)
        self.refresh_nav_tree()
        self._update_status_bar()
        self._mark_dirty()

    def add_editor_tab(self, title: str | None = None, switch_to: bool = True) -> EditorTab:
        if not title:
            title, ok = QInputDialog.getText(
                self, "Nytt textdokument", "Namn på textfliken:",
                text=f"Kapitel {len(self.editor_tabs) + 1}"
            )
            if not ok or not title.strip():
                title = f"Dokument {len(self.editor_tabs) + 1}"
            else:
                title = title.strip()

        ed = EditorTab(title=title)
        ed.set_quiet(getattr(self, "quiet_writing", False))
        ed.tagSelected.connect(self.open_tag_overview)
        ed.sendToBoard.connect(self.send_to_board)
        ed.contentChanged.connect(lambda tab=ed: self._on_editor_changed(tab))
        self.editor_tabs.append(ed)

        self.tabs.insertTab(self.tabs.count(), ed, title)
        if switch_to:
            self.tabs.setCurrentWidget(ed)
        self.refresh_nav_tree()
        self._mark_dirty()
        return ed

    def add_board_tab(self, title: str | None = None, switch_to: bool = True) -> BoardTab:
        if not title:
            title, ok = QInputDialog.getText(
                self, "Ny anslagstavla", "Namn på anslagstavlan:",
                text=f"Tavla {len(self.board_tabs) + 1}"
            )
            if not ok or not title.strip():
                title = f"Tavla {len(self.board_tabs) + 1}"
            else:
                title = title.strip()

        bt = BoardTab(title=title)
        bt.view.link_mgr = self.link_mgr
        bt.boardChanged.connect(lambda tab=bt: self._on_board_changed(tab))
        bt.sourceRequested.connect(self.go_to_source)
        bt.view.zoomChanged.connect(lambda _: self._update_status_bar())
        bt.snap_toggle.toggled.connect(lambda _: self._update_status_bar())
        self.board_tabs.append(bt)

        self.tabs.insertTab(self.tabs.count(), bt, title)
        if switch_to:
            self.tabs.setCurrentWidget(bt)
        self.refresh_nav_tree()
        self._mark_dirty()
        return bt

    def add_pdf_tab(self, title: str | None = None, switch_to: bool = True) -> PdfTab:
        if not title:
            title, ok = QInputDialog.getText(
                self, "Ny PDF-flik", "Namn på PDF-fliken:",
                text=f"PDF {len(self.pdf_tabs) + 1}"
            )
            if not ok or not title.strip():
                title = f"PDF {len(self.pdf_tabs) + 1}"
            else:
                title = title.strip()

        pt = PdfTab(title=title)
        pt.tagSelected.connect(self.open_tag_overview)
        pt.sendToBoard.connect(self.send_to_board)
        pt.contentChanged.connect(lambda tab=pt: self._on_pdf_changed(tab))
        pt.viewStateChanged.connect(self._update_status_bar)
        self.pdf_tabs.append(pt)

        self.tabs.insertTab(self.tabs.count(), pt, title)
        if switch_to:
            self.tabs.setCurrentWidget(pt)
        self.refresh_nav_tree()
        self._mark_dirty()
        return pt

    def new_pdf_tab(self):
        pt = self.add_pdf_tab(switch_to=True)
        pt.open_pdf_dialog()

    def _widget_title(self, widget) -> str:
        return widget.board_title if isinstance(widget, BoardTab) else getattr(widget, "doc_title", "")

    def on_tab_close_requested(self, index: int):
        """Kryss på fliken = bara stäng den. Innehållet finns kvar och öppnas igen via trädet."""
        widget = self.tabs.widget(index)
        if widget is None or widget == self.tag_tab:
            return
        if not isinstance(widget, (EditorTab, BoardTab, PdfTab)):
            return
        title = self._widget_title(widget)
        self.tabs.removeTab(index)
        widget.hide()
        self._closed_tabs.append({"hidden": widget, "title": title})
        self._trim_closed_tabs()
        self.refresh_nav_tree()
        self._update_status_bar()
        self._mark_dirty()
        self.status_bar.showMessage(
            f"Stängde fliken \"{title}\". Den finns kvar i projektträdet – klicka där för att öppna den igen.", 8000)
        self._update_reopen_action()

    SNAPSHOT_MAX_BYTES = 150 * 1024 * 1024
    SNAPSHOT_MAX_COUNT = 8

    @staticmethod
    def _approx_size(node) -> int:
        if isinstance(node, str):
            return len(node)
        if isinstance(node, dict):
            return sum(MainWindow._approx_size(v) for v in node.values())
        if isinstance(node, list):
            return sum(MainWindow._approx_size(v) for v in node)
        return 8

    def _trim_closed_tabs(self):
        """Håller ångra-listan liten: få borttagna objekt och högst ~150 MB data i minnet."""
        del self._closed_tabs[:-40]
        snaps = [e for e in self._closed_tabs if "data" in e]
        total = 0
        keep = []
        for e in reversed(snaps):           # nyast först
            size = e.setdefault("_size", self._approx_size(e["data"]))
            if len(keep) < self.SNAPSHOT_MAX_COUNT and (total + size <= self.SNAPSHOT_MAX_BYTES or not keep):
                keep.append(e)
                total += size
        drop = [e for e in snaps if e not in keep]
        if drop:
            self._closed_tabs = [e for e in self._closed_tabs if e not in drop]

    def delete_tab_widget(self, widget, ask: bool = True) -> bool:
        """Permanent borttagning av ett textdokument, en anslagstavla eller en PDF (görs från träddiagrammet)."""
        if isinstance(widget, EditorTab):
            if len(self.editor_tabs) <= 1:
                QMessageBox.information(self, "Minst en textflik", "Projektet behöver minst ett textdokument.")
                return False
            kind, label = "editor", "textdokumentet"
        elif isinstance(widget, BoardTab):
            if len(self.board_tabs) <= 1:
                QMessageBox.information(self, "Minst en tavla", "Projektet behöver minst en anslagstavla.")
                return False
            kind, label = "board", "anslagstavlan"
        elif isinstance(widget, PdfTab):
            kind, label = "pdf", "PDF-dokumentet"
        else:
            return False
        title = self._widget_title(widget)
        if ask:
            reply = QMessageBox.question(
                self, "Ta bort permanent",
                f"Ta bort {label} \"{title}\" från projektet?\n\nDu kan ångra med Ctrl+Skift+T.",
                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No)
            if reply != QMessageBox.StandardButton.Yes:
                return False

        cats = [c["id"] for c in self._categories_of(widget)]
        try:
            snapshot = widget.get_data()
        except Exception:
            snapshot = None
        # Rensa gamla "stängd flik"-poster för objektet.
        self._closed_tabs = [e for e in self._closed_tabs if e.get("hidden") is not widget]
        if snapshot is not None:
            self._closed_tabs.append({"kind": kind, "title": title, "data": snapshot, "cats": cats})
            self._trim_closed_tabs()

        uid = self._uid_of(widget)
        for c in self.categories:
            if uid in c["members"]:
                c["members"].remove(uid)
        idx = self.tabs.indexOf(widget)
        if idx >= 0:
            self.tabs.removeTab(idx)
        if kind == "editor":
            self.editor_tabs.remove(widget)
        elif kind == "board":
            self.board_tabs.remove(widget)
            link_rec = self.link_mgr.prune(record=True)      # länkar till tavlans lappar tas bort (och kommer tillbaka vid ångra)
            if snapshot is not None and self._closed_tabs and self._closed_tabs[-1].get("data") is snapshot:
                self._closed_tabs[-1]["links"] = link_rec
        else:
            self.pdf_tabs.remove(widget)
            widget.close_document()
        widget.deleteLater()
        self.tag_tab.refresh_view()
        self.refresh_nav_tree()
        self._update_status_bar()
        self._mark_dirty()
        self.status_bar.showMessage(f"Tog bort \"{title}\" – Ctrl+Skift+T ångrar.", 8000)
        self._update_reopen_action()
        return True

    def _update_reopen_action(self):
        act = getattr(self, "act_reopen_tab", None)
        if act is not None:
            act.setEnabled(bool(self._closed_tabs))
            if self._closed_tabs:
                act.setText(f"Återställ stängd/borttagen flik: {self._closed_tabs[-1]['title']}")
            else:
                act.setText("Återställ stängd flik")

    def reopen_closed_tab(self):
        while self._closed_tabs:
            entry = self._closed_tabs.pop()
            hidden = entry.get("hidden")
            if hidden is not None:
                if hidden not in self._all_doc_widgets() or self.tabs.indexOf(hidden) >= 0:
                    continue
                self._ensure_open(hidden)
                self.tabs.setCurrentWidget(hidden)
                self._update_reopen_action()
                self.status_bar.showMessage(f"Öppnade \"{entry['title']}\" igen.", 5000)
                return
            kind, title, data = entry["kind"], entry["title"], entry["data"]
            was_loading = self._loading_state
            self._loading_state = True
            try:
                if kind == "editor":
                    widget = self.add_editor_tab(title, switch_to=False)
                elif kind == "board":
                    widget = self.add_board_tab(title, switch_to=False)
                else:
                    widget = self.add_pdf_tab(title, switch_to=False)
                widget.load_data(data)
                if entry.get("links"):
                    self.link_mgr.apply(entry["links"])
            finally:
                self._loading_state = was_loading
            uid = self._uid_of(widget)
            for cid in entry.get("cats", []):
                cat = self._category_by_id(cid)
                if cat and uid not in cat["members"]:
                    cat["members"].append(uid)
            self.tabs.setCurrentWidget(widget)
            self.tag_tab.refresh_view()
            self.refresh_nav_tree()
            self._mark_dirty()
            self._update_reopen_action()
            self.status_bar.showMessage(f"Återställde \"{title}\".", 5000)
            return
        self._update_reopen_action()
        self.status_bar.showMessage("Inga stängda flikar att återställa.", 4000)

    def active_editor_tab(self) -> EditorTab | None:
        w = self.tabs.currentWidget()
        if isinstance(w, EditorTab):
            return w
        for ed in self.editor_tabs:
            if self.tabs.indexOf(ed) >= 0:
                return ed
        return self.editor_tabs[0] if self.editor_tabs else None

    def active_board_tab(self) -> BoardTab | None:
        w = self.tabs.currentWidget()
        if isinstance(w, BoardTab):
            return w
        for bt in self.board_tabs:
            if self.tabs.indexOf(bt) >= 0:
                return bt
        return self.board_tabs[0] if self.board_tabs else None

    def focus_search(self):
        self.search_input.setFocus()
        self.search_input.selectAll()
        if self.search_input.text().strip():
            self._position_search_popup()
            self.search_popup.show()

    def _search_now(self):
        self._search_timer.stop()
        self.run_project_search()

    def clear_search(self):
        self._search_timer.stop()
        self.search_input.clear()
        self.search_popup.clear()
        self.search_popup.hide()
        self.search_status_label.setText("")

    def _position_search_popup(self):
        top_left = self.search_input.mapToGlobal(QPoint(0, self.search_input.height() + 3))
        self.search_popup.move(top_left)
        self.search_popup.setFixedWidth(max(420, self.search_input.width()))

    def run_project_search(self):
        query = self.search_input.text().strip()
        self.search_popup.clear()

        if not query:
            self.search_popup.hide()
            self.search_status_label.setText("")
            return

        total_text = 0
        for ed in self.editor_tabs:
            for m in ed.search_text(query):
                total_text += 1
                item = QListWidgetItem(f"Text · {ed.doc_title}: \"{m['snippet']}\"")
                item.setData(Qt.ItemDataRole.UserRole, ("editor", ed, m["position"], m["length"]))
                self.search_popup.addItem(item)

        total_board = 0
        for bt in self.board_tabs:
            for m in bt.search_board(query):
                total_board += 1
                tags_txt = "  [" + ", ".join(f"#{t}" for t in m["tags"]) + "]" if m["tags"] else ""
                item = QListWidgetItem(f"Tavla · {m['title']}: {m['snippet']}{tags_txt}")
                item.setData(Qt.ItemDataRole.UserRole, ("board", bt, m["node_id"]))
                self.search_popup.addItem(item)

        total_pdf = 0
        for pt in self.pdf_tabs:
            for m in pt.search_text(query):
                total_pdf += 1
                item = QListWidgetItem(f"PDF · {pt.doc_title} · sida {m['page'] + 1}: \"{m['snippet']}\"")
                item.setData(Qt.ItemDataRole.UserRole, ("pdf", pt, m["page"], m["rects"]))
                self.search_popup.addItem(item)

        total_inbox = 0
        ql = query.lower()
        for e in self.inbox_panel.entries:
            if ql in (e.get("text") or "").lower() or any(ql in t.lower() for t in e.get("tags", [])):
                total_inbox += 1
                snippet = " ".join((e.get("text") or "(bild)").split())[:90]
                tags_txt = "  [" + ", ".join(f"#{t}" for t in e["tags"]) + "]" if e.get("tags") else ""
                item = QListWidgetItem(f"Inkorg: {snippet}{tags_txt}")
                item.setData(Qt.ItemDataRole.UserRole, ("inbox", e["id"]))
                self.search_popup.addItem(item)

        total = total_text + total_board + total_pdf + total_inbox
        self.search_status_label.setText(f"{total} träff{'ar' if total != 1 else ''}")

        if total == 0:
            empty_item = QListWidgetItem("Inga träffar i projektet.")
            empty_item.setFlags(Qt.ItemFlag.NoItemFlags)
            self.search_popup.addItem(empty_item)

        self._position_search_popup()
        self.search_popup.show()

    def on_search_result_clicked(self, item: QListWidgetItem):
        payload = item.data(Qt.ItemDataRole.UserRole)
        if not payload:
            return
        if payload[0] == "editor":
            _, ed_widget, pos, length = payload
            self.go_to_editor_match_widget(ed_widget, pos, length)
        elif payload[0] == "board":
            _, bt_widget, node_id = payload
            self.go_to_board_match_widget(bt_widget, node_id)
        elif payload[0] == "pdf":
            _, pdf_widget, page, rects = payload
            self.go_to_pdf_match_widget(pdf_widget, page, rects)
        elif payload[0] == "inbox":
            self._show_inbox_entry(payload[1])
        self.search_popup.hide()

    def send_to_board(self, payload: dict):
        if not self.board_tabs:
            return
        target = self.tabs.currentWidget() if isinstance(self.tabs.currentWidget(), BoardTab) else None
        if target is None:
            if len(self.board_tabs) == 1:
                target = self.board_tabs[0]
            else:
                titles = [b.board_title for b in self.board_tabs]
                last = getattr(self, "_last_send_board_uid", None)
                start = next((i for i, b in enumerate(self.board_tabs) if b.uid == last), 0)   # senast använda tavlan förvald
                choice, ok = QInputDialog.getItem(self, "Skicka till tavla", "Välj anslagstavla:", titles, start, False)
                if not ok:
                    return
                target = self.board_tabs[titles.index(choice)]
        self._last_send_board_uid = target.uid
        self._ensure_open(target)
        src = payload.get("source") or {}
        text = payload["text"]
        if len(text) > 700:
            text = text[:700].rstrip() + "…"
        note_text = f"{text}\n\n— {src.get('title', '')}".rstrip(" —\n") if src.get("title") else text
        target.view.add_note_card(text=note_text, tags=payload.get("tags") or [], source=src or None)
        self.status_bar.showMessage(f"Skickade markeringen till \"{target.board_title}\".", 5000)

    def go_to_source(self, src: dict):
        uid = src.get("uid")
        if src.get("kind") == "editor":
            for ed in self.editor_tabs:
                if ed.uid == uid:
                    self.go_to_editor_match_widget(ed, int(src.get("position", 0)), int(src.get("length", 0)))
                    return
        elif src.get("kind") == "pdf":
            for pt in self.pdf_tabs:
                if pt.uid == uid:
                    self.go_to_pdf_match_widget(pt, int(src.get("page", 0)), src.get("rects") or [])
                    return
        self.status_bar.showMessage("Källan finns inte längre i projektet.", 5000)

    # ----- Inkorg -----
    def set_inbox_visible(self, visible: bool):
        visible = bool(visible)
        self.inbox_panel.setVisible(visible)
        self.btn_inbox.blockSignals(True)
        self.btn_inbox.setChecked(visible)
        self.btn_inbox.blockSignals(False)
        if visible:
            sizes = self.splitter.sizes()
            if len(sizes) == 3 and sizes[2] < 200:
                take = 400 - sizes[2]
                sizes[1] = max(300, sizes[1] - take)
                sizes[2] = 400
                self.splitter.setSizes(sizes)
            QTimer.singleShot(0, self.inbox_panel.scroll_to_end)
            self.inbox_panel.input.setFocus()

    def _show_inbox_entry(self, eid: str):
        self.set_inbox_visible(True)
        QTimer.singleShot(0, lambda: self.inbox_panel.focus_entry(eid))

    def toggle_inbox(self):
        self.set_inbox_visible(not self.inbox_panel.isVisible())

    def _on_inbox_changed(self):
        self._update_inbox_button()
        self._mark_dirty()

    def _update_inbox_button(self):
        n = len(self.inbox_panel.entries)
        self.btn_inbox.setText(f"Inkorg ({n})" if n else "Inkorg")

    def _inbox_targets(self) -> dict:
        return {"boards": [(b.board_title, b) for b in self.board_tabs],
                "editors": [(e.doc_title, e) for e in self.editor_tabs]}

    def _inbox_send(self, kind: str, widget, payload: dict):
        """Skickar text/bild från inkorgen. Returnerar målets titel (eller None om inget skickades)."""
        text = payload.get("text") or ""
        png = payload.get("image")
        if kind == "board":
            target = widget if widget is not None else self.add_board_tab(None, switch_to=False)
            if target is None:
                return None
            self._ensure_open(target)
            view = target.view
            tags = payload.get("tags") or []
            center = view.mapToScene(view.viewport().rect().center())
            if text:
                view.add_note_card(text=simplify_math_in_text(text), pos=center, tags=tags)
                y = 150.0
                for kind, val, _d in split_math_text(text):
                    if kind == "math" and latex_to_unicode(val) is None:
                        fc = view.make_formula_card(val)
                        if fc is not None:
                            fc.setPos(center + QPointF(0, y))
                            view.undo_stack.push(AddNodeCommand(view, fc, "Lägg till formel"))
                            y += fc.sceneBoundingRect().height() + 10
            if png:
                card = ImageCard(None, png=png, tags=[] if text else tags)
                card.setPos(center + (QPointF(30, 30) if text else QPointF(0, 0)))
                view.undo_stack.push(AddNodeCommand(view, card, "Lägg till bild"))
            self.status_bar.showMessage(f"Skickade till anslagstavlan \"{target.board_title}\".", 5000)
            return target.board_title
        target = widget if widget is not None else self.add_editor_tab(None, switch_to=False)
        if target is None:
            return None
        self._ensure_open(target)
        ed = target.editor
        cur = QTextCursor(ed.document())
        cur.movePosition(QTextCursor.MoveOperation.End)
        if not ed.document().isEmpty():
            cur.insertBlock()
        if text:
            ed.insert_text_with_math(text, cur)
        if png:
            img = QImage.fromData(png)
            if not img.isNull():
                if text:
                    cur.insertBlock()
                ed.insert_image(img, cur)
        ed.setTextCursor(cur)
        ed.ensureCursorVisible()
        self.status_bar.showMessage(f"Skickade till textdokumentet \"{target.doc_title}\".", 5000)
        return target.doc_title

    def add_defined_tags(self, names: list[str]):
        for n in names:
            n = n.strip().lstrip("#").strip()
            if n and n not in self.defined_tags:
                self.defined_tags.append(n)
        self.refresh_nav_tree()
        self._mark_dirty()

    def all_project_tags(self) -> set[str]:
        tags: set[str] = set(self.defined_tags) | self.inbox_panel.all_tags()
        for ed in self.editor_tabs:
            for seg in ed.get_all_tagged_segments():
                tags.update(seg["tags"])
        for bt in self.board_tabs:
            for it in bt.get_all_tagged_items():
                tags.update(it["tags"])
        for pt in self.pdf_tabs:
            for seg in pt.get_all_tagged_segments():
                tags.update(seg["tags"])
        return tags

    def tag_counts(self) -> dict[str, list[int]]:
        counts: dict[str, list[int]] = {}
        for idx, groups in enumerate((
            [s for ed in self.editor_tabs for s in ed.get_all_tagged_segments()],
            [i for bt in self.board_tabs for i in bt.get_all_tagged_items()],
            [s for pt in self.pdf_tabs for s in pt.get_all_tagged_segments()],
            self.inbox_panel.tagged_items(),
        )):
            for item in groups:
                for t in item["tags"]:
                    counts.setdefault(t, [0, 0, 0, 0])[idx] += 1
        for t in self.defined_tags:
            counts.setdefault(t, [0, 0, 0, 0])
        return counts

    def _set_tag_note(self, tag: str, note: str):
        if note:
            self.tag_notes[tag] = note
        else:
            self.tag_notes.pop(tag, None)
        self._mark_dirty()

    def rename_tag_everywhere(self, old: str, new: str | None) -> int:
        """Byter namn på (new=str, slår ihop om den redan finns) eller tar bort (new=None) en tagg i hela projektet."""
        total = 0
        for tab in list(self.editor_tabs) + list(self.board_tabs) + list(self.pdf_tabs):
            total += tab.replace_tag(old, new)
        total += self.inbox_panel.replace_tag(old, new)
        renamed = []
        for t in self.defined_tags:
            t2 = new if t == old else t
            if t2 and t2 not in renamed:
                renamed.append(t2)
        self.defined_tags = renamed
        note = self.tag_notes.pop(old, None)
        if note and new:
            self.tag_notes[new] = (self.tag_notes.get(new, "") + ("\n" if new in self.tag_notes else "") + note)
        self.refresh_nav_tree()
        self.tag_tab.refresh_view(new or None)
        self._mark_dirty()
        return total

    def open_tag_manager(self):
        dlg = QDialog(self)
        dlg.setWindowTitle("Hantera taggar")
        dlg.resize(560, 460)
        lay = QVBoxLayout(dlg)
        lay.addWidget(QLabel("Byt namn, slå ihop eller ta bort taggar i hela projektet (text, tavlor och PDF)."))
        table = QTableWidget(0, 5)
        table.setHorizontalHeaderLabels(["Tagg", "Text", "Tavla", "PDF", "Inkorg"])
        table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        table.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        lay.addWidget(table)

        def fill():
            table.setRowCount(0)
            for tag, (a, b, c, d) in sorted(self.tag_counts().items(), key=lambda kv: kv[0].lower()):
                r = table.rowCount()
                table.insertRow(r)
                cells = [f"#{tag}", str(a), str(b), str(c), str(d)]
                for col, txt in enumerate(cells):
                    cell = QTableWidgetItem(txt)
                    if col == 0:
                        cell.setForeground(QBrush(get_tag_color(tag)))
                        cell.setData(Qt.ItemDataRole.UserRole, tag)
                    table.setItem(r, col, cell)

        def current_tag():
            r = table.currentRow()
            item = table.item(r, 0) if r >= 0 else None
            return item.data(Qt.ItemDataRole.UserRole) if item else None

        def do_rename():
            tag = current_tag()
            if not tag:
                return
            name, ok = QInputDialog.getText(
                dlg, "Byt namn / slå ihop",
                f"Nytt namn för #{tag} (ett befintligt namn slår ihop taggarna):", text=tag
            )
            name = name.strip().lstrip("#").strip()
            if ok and name and name != tag:
                self.rename_tag_everywhere(tag, name)
                fill()

        def do_delete():
            tag = current_tag()
            if not tag:
                return
            if QMessageBox.question(
                dlg, "Ta bort tagg", f"Ta bort #{tag} överallt i projektet? Texten påverkas inte.",
                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No
            ) == QMessageBox.StandardButton.Yes:
                self.rename_tag_everywhere(tag, None)
                fill()

        row = QHBoxLayout()
        b1 = QPushButton("Byt namn / slå ihop...")
        b1.clicked.connect(do_rename)
        b2 = QPushButton("Ta bort överallt")
        b2.clicked.connect(do_delete)
        b3 = QPushButton("Stäng")
        b3.clicked.connect(dlg.accept)
        row.addWidget(b1)
        row.addWidget(b2)
        row.addStretch()
        row.addWidget(b3)
        lay.addLayout(row)
        fill()
        self._tag_manager_dialog = dlg
        dlg.exec()

    def open_tag_overview(self, tag_name):
        self.tag_tab.refresh_view(tag_name)
        self.tabs.setCurrentWidget(self.tag_tab)

    def go_to_editor_match_widget(self, ed_widget: EditorTab, pos: int, length: int):
        if ed_widget in self.editor_tabs:
            self._ensure_open(ed_widget)
            self.tabs.setCurrentWidget(ed_widget)
            ed_widget.jump_to_position(pos, length)

    def go_to_board_match_widget(self, bt_widget: BoardTab, node_id: str):
        if bt_widget in self.board_tabs:
            self._ensure_open(bt_widget)
            self.tabs.setCurrentWidget(bt_widget)
            bt_widget.focus_node(node_id)

    def go_to_pdf_match_widget(self, pdf_widget: PdfTab, page: int, rects):
        if pdf_widget in self.pdf_tabs:
            self._ensure_open(pdf_widget)
            self.tabs.setCurrentWidget(pdf_widget)
            pdf_widget.jump_to(page, rects)

    def on_tab_changed(self, index):
        if self.tabs.widget(index) == self.tag_tab:
            self.tag_tab.refresh_view()
        self._update_status_bar()

    def _confirm_discard_changes(self, action_label: str) -> bool:
        if not self.has_unsaved_changes:
            return True
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Warning)
        box.setWindowTitle("Osparade ändringar")
        box.setText(f"Projektet har osparade ändringar. Vill du spara dem innan du {action_label}?")
        btn_save = box.addButton("Spara", QMessageBox.ButtonRole.AcceptRole)
        btn_discard = box.addButton("Spara inte", QMessageBox.ButtonRole.DestructiveRole)
        box.addButton("Avbryt", QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(btn_save)
        box.exec()
        clicked = box.clickedButton()
        if clicked == btn_save:
            self.save_project()
            return not self.has_unsaved_changes
        return clicked == btn_discard

    def closeEvent(self, event):
        self.search_popup.hide()
        if self._confirm_discard_changes("stänger programmet"):
            self._autosave_timer.stop()
            self._discard_recovery()
            event.accept()
        else:
            event.ignore()

    # ---------- autospar / kraschåterställning ----------
    def _cleanup_stale_files(self):
        """Tar bort kvarglömda temporärfiler och håller felloggen liten."""
        d = self._recovery_dir()
        try:
            for name in os.listdir(d):
                full = os.path.join(d, name)
                if name.endswith((".part", ".tmp")) and os.path.isfile(full):
                    os.remove(full)
        except OSError:
            pass

    def _recovery_dir(self) -> str:
        return os.environ.get("CWP_RECOVERY_DIR") or os.path.join(os.path.expanduser("~"), ".completewriterpro")

    def _recovery_path(self) -> str:
        """Katalog med autosparningen (project.json + assets/)."""
        return os.path.join(self._recovery_dir(), "recovery")

    def _legacy_recovery_path(self) -> str:
        return os.path.join(self._recovery_dir(), "recovery.cwproj")

    def _recovery_meta_path(self) -> str:
        return os.path.join(self._recovery_dir(), "recovery.json")

    def _collect_project_data(self, sink: AssetSink | None = None) -> dict:
        global _ASSET_SINK
        _ASSET_SINK = sink
        try:
            return self._collect_project_data_inner()
        finally:
            _ASSET_SINK = None

    def _collect_project_data_inner(self) -> dict:
        return {
            "type": "full_project_v3",
            "editors": [ed.get_data() for ed in self.editor_tabs],
            "boards": [bt.get_data() for bt in self.board_tabs],
            "pdfs": [pt.get_data() for pt in self.pdf_tabs],
            "tag_notes": dict(self.tag_notes),
            "defined_tags": list(self.defined_tags),
            "inbox": self.inbox_panel.get_data(),
            "categories": [{"id": c["id"], "name": c["name"], "members": list(c["members"]),
                            "parent": c.get("parent") or None} for c in self.categories],
            "ui": self._collect_ui_state(),
        }

    def _collect_ui_state(self) -> dict:
        order = []
        for i in range(self.tabs.count()):
            w = self.tabs.widget(i)
            order.append("__tags__" if w is self.tag_tab else self._uid_of(w))
        cur = self.tabs.currentWidget()
        return {"open": [u for u in order if u], "current": "__tags__" if cur is self.tag_tab else self._uid_of(cur),
                "inbox_open": self.inbox_panel.isVisible()}

    def _apply_ui_state(self, ui):
        """Återställer vilka flikar som är öppna och i vilken ordning. Äldre projekt öppnar allt."""
        self.set_inbox_visible(bool(ui.get("inbox_open"))) if isinstance(ui, dict) else self.set_inbox_visible(False)
        if not isinstance(ui, dict) or not isinstance(ui.get("open"), list):
            tag_idx = self.tabs.indexOf(self.tag_tab)
            if tag_idx >= 0 and tag_idx != self.tabs.count() - 1:
                self.tabs.tabBar().moveTab(tag_idx, self.tabs.count() - 1)
            return
        wanted = []
        for uid in ui["open"]:
            w = self.tag_tab if uid == "__tags__" else self._widget_by_uid(uid)
            if w is not None and w not in wanted:
                wanted.append(w)
        if self.tag_tab not in wanted:
            wanted.append(self.tag_tab)
        for i in reversed(range(self.tabs.count())):
            w = self.tabs.widget(i)
            if w not in wanted:
                self.tabs.removeTab(i)
                w.hide()
        for pos, w in enumerate(wanted):
            idx = self.tabs.indexOf(w)
            if idx >= 0 and idx != pos:
                self.tabs.tabBar().moveTab(idx, pos)
        cur_uid = ui.get("current")
        cur = self.tag_tab if cur_uid == "__tags__" else self._widget_by_uid(cur_uid) if cur_uid else None
        if cur is not None and self.tabs.indexOf(cur) >= 0:
            self.tabs.setCurrentWidget(cur)
        elif self.tabs.count():
            self.tabs.setCurrentIndex(0)

    def _autosave(self, force: bool = False):
        if not self.has_unsaved_changes or self._loading_state:
            return
        if not force and self._autosaved_rev == self._dirty_rev:
            return          # inget har ändrats sedan förra autosparningen – skriv inte om filen
        try:
            os.makedirs(self._recovery_dir(), exist_ok=True)
            sink = AssetSink(self._recovery_path(), self._asset_cache)
            os.makedirs(self._recovery_path(), exist_ok=True)
            data = self._collect_project_data(sink)
            write_recovery_dir(self._recovery_path(), data, sink.used)
            with open(self._recovery_meta_path(), "w", encoding="utf-8") as f:
                json.dump({"original": self.current_project_path, "saved": time.strftime("%Y-%m-%d %H:%M:%S")}, f)
            self._autosaved_rev = self._dirty_rev
            self.status_bar.showMessage("Autosparat återställningskopia.", 2500)
        except Exception:
            pass  # autospar får aldrig störa skrivandet

    def _discard_recovery(self):
        shutil.rmtree(self._recovery_path(), ignore_errors=True)
        self._asset_cache.clear()
        for path in (self._legacy_recovery_path(), self._recovery_meta_path()):
            try:
                os.remove(path)
            except OSError:
                pass

    def _offer_recovery(self):
        self._cleanup_stale_files()
        if getattr(self, "_skip_recovery", False):      # programmet startades genom att öppna en projektfil
            return
        path = self._recovery_path()
        if not os.path.exists(os.path.join(path, "project.json")):
            path = self._legacy_recovery_path()      # äldre versioner sparade en enda fil
        if not os.path.exists(path) or self.has_unsaved_changes:
            return
        meta = {}
        try:
            with open(self._recovery_meta_path(), "r", encoding="utf-8") as f:
                meta = json.load(f)
        except Exception:
            pass
        when = meta.get("saved", "okänd tid")
        orig = meta.get("original") or "ett namnlöst projekt"
        reply = QMessageBox.question(
            self, "Återställ osparat arbete",
            f"Programmet avslutades utan att spara. En autosparad kopia av {orig} ({when}) finns kvar.\n\n"
            "Vill du öppna den?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.Yes
        )
        if reply == QMessageBox.StandardButton.Yes:
            if self._load_project_file(path, remember_path=False):
                self.current_project_path = meta.get("original")
                self.has_unsaved_changes = True
                self._update_window_title()
        else:
            self._discard_recovery()

    def create_menu(self):
        menubar = self.menuBar()
        file_menu = menubar.addMenu("Arkiv")

        act_new = QAction("Nytt projekt", self)
        act_new.setShortcut(QKeySequence("Ctrl+N"))
        act_new.triggered.connect(self.new_project)
        file_menu.addAction(act_new)

        act_open_proj = QAction("Öppna projekt...", self)
        act_open_proj.setShortcut(QKeySequence("Ctrl+O"))
        act_open_proj.triggered.connect(self.open_project)
        file_menu.addAction(act_open_proj)

        act_save_proj = QAction("Spara projekt", self)
        act_save_proj.setShortcut(QKeySequence("Ctrl+S"))
        act_save_proj.triggered.connect(self.save_project)
        file_menu.addAction(act_save_proj)

        act_save_proj_as = QAction("Spara projekt som...", self)
        act_save_proj_as.setShortcut(QKeySequence("Ctrl+Shift+S"))
        act_save_proj_as.triggered.connect(self.save_project_as)
        file_menu.addAction(act_save_proj_as)

        file_menu.addSeparator()

        act_add_doc = QAction("Ny textflik...", self)
        act_add_doc.triggered.connect(lambda: self.add_editor_tab(switch_to=True))
        file_menu.addAction(act_add_doc)

        act_add_board = QAction("Ny anslagstavla...", self)
        act_add_board.triggered.connect(lambda: self.add_board_tab(switch_to=True))
        file_menu.addAction(act_add_board)

        act_add_pdf = QAction("Ny PDF-flik...", self)
        act_add_pdf.triggered.connect(self.new_pdf_tab)
        file_menu.addAction(act_add_pdf)

        file_menu.addSeparator()

        act_export = QAction("Exportera manus...", self)
        act_export.setShortcut(QKeySequence("Ctrl+E"))
        act_export.triggered.connect(self.export_manuscript_dialog)
        file_menu.addAction(act_export)

        act_save_text = QAction("Spara aktiv text separat...", self)
        act_save_text.triggered.connect(lambda: self.active_editor_tab() and self.active_editor_tab().save_text_file())
        file_menu.addAction(act_save_text)

        act_open_text = QAction("Öppna textfil i aktiv flik...", self)
        act_open_text.triggered.connect(lambda: self.active_editor_tab() and self.active_editor_tab().open_text_file())
        file_menu.addAction(act_open_text)

        file_menu.addSeparator()

        act_export_board = QAction("Exportera aktiv tavla separat...", self)
        act_export_board.triggered.connect(lambda: self.active_board_tab() and self.active_board_tab().export_board_file())
        file_menu.addAction(act_export_board)

        act_import_board = QAction("Ladda tavla i aktiv flik...", self)
        act_import_board.triggered.connect(lambda: self.active_board_tab() and self.active_board_tab().load_board_file())
        file_menu.addAction(act_import_board)

        edit_menu = menubar.addMenu("Redigera")
        self.act_reopen_tab = QAction("Återställ stängd flik", self)
        self.act_reopen_tab.setShortcut(QKeySequence("Ctrl+Shift+T"))
        self.act_reopen_tab.triggered.connect(self.reopen_closed_tab)
        edit_menu.addAction(self.act_reopen_tab)
        self.act_inbox = QAction("Inkorg (visa/dölj)", self)
        self.act_inbox.setShortcut(QKeySequence("Ctrl+Shift+I"))
        self.act_inbox.triggered.connect(self.toggle_inbox)
        edit_menu.addAction(self.act_inbox)
        self._update_reopen_action()
        edit_menu.addSeparator()
        act_tag_mgr = QAction("Hantera taggar...", self)
        act_tag_mgr.triggered.connect(self.open_tag_manager)
        edit_menu.addAction(act_tag_mgr)
        edit_menu.addSeparator()
        act_img2tex = QAction("Bild till LaTeX…", self)
        act_img2tex.setShortcut(QKeySequence("Ctrl+Shift+L"))
        act_img2tex.setToolTip("Klistra in eller klipp ut en bild på en formel och få LaTeX-koden")
        act_img2tex.triggered.connect(self.open_image_to_latex)
        edit_menu.addAction(act_img2tex)
        act_find = QAction("Sök och ersätt i aktiv text (Ctrl+H)", self)
        act_find.triggered.connect(lambda: self.active_editor_tab() and self.active_editor_tab().show_find_panel(True))
        edit_menu.addAction(act_find)
        act_goal = QAction("Ordmål för aktiv text...", self)
        act_goal.triggered.connect(self.set_word_goal_dialog)
        edit_menu.addAction(act_goal)
        self.act_spell = QAction("Stavningskontroll (svenska)", self)
        self.act_spell.setCheckable(True)
        self.act_spell.setEnabled(EditorTab.spellcheck_available())
        if not self.act_spell.isEnabled():
            self.act_spell.setToolTip("Kräver pyenchant och svensk hunspell-ordlista")
        self.act_spell.toggled.connect(self.toggle_spellcheck)
        edit_menu.addAction(self.act_spell)

        view_menu = menubar.addMenu("Visa")
        self.act_focus = QAction("Fokusläge", self)
        self.act_focus.setShortcut(QKeySequence("F11"))
        self.act_focus.setCheckable(True)
        self.act_focus.setToolTip("Döljer träd, flikfält, inkorg, verktygsrader, meny och statusfält")
        self.act_focus.toggled.connect(self.btn_focus_mode.setChecked)
        view_menu.addAction(self.act_focus)
        self.act_calm = QAction("Lugnt gränssnitt (verktygsrader tonas bort)", self)
        self.act_calm.setCheckable(True)
        self.act_calm.toggled.connect(self.set_calm_ui)
        view_menu.addAction(self.act_calm)
        self.act_quiet = QAction("Skrivro i textdokument (dämpa övriga stycken)", self)
        self.act_quiet.setCheckable(True)
        self.act_quiet.toggled.connect(self.set_quiet_writing)
        view_menu.addAction(self.act_quiet)

    @staticmethod
    def _chosen_chapters(lst, ordered) -> list:
        """Ikryssade kapitel i den ordning de står i listan (efter eventuell omflyttning)."""
        out = []
        for r in range(lst.count()):
            it = lst.item(r)
            if it.checkState() == Qt.CheckState.Checked:
                out.append(ordered[it.data(Qt.ItemDataRole.UserRole)])
        return out

    @staticmethod
    def _move_export_row(lst, delta: int):
        r = lst.currentRow()
        t = r + delta
        if r < 0 or not 0 <= t < lst.count():
            return
        it = lst.takeItem(r)
        lst.insertItem(t, it)
        lst.setCurrentRow(t)

    def export_manuscript_dialog(self):
        dlg = QDialog(self)
        dlg.setWindowTitle("Exportera manus")
        dlg.resize(420, 380)
        lay = QVBoxLayout(dlg)
        lay.addWidget(QLabel("Bocka i kapitlen som ska ingå. Dra för att ändra ordningen – de exporteras uppifrån och ner:"))
        lst = QListWidget()
        lst.setDragDropMode(QAbstractItemView.DragDropMode.InternalMove)
        lst.setDefaultDropAction(Qt.DropAction.MoveAction)
        ordered = [self.tabs.widget(i) for i in range(self.tabs.count()) if isinstance(self.tabs.widget(i), EditorTab)]
        ordered += [ed for ed in self.editor_tabs if ed not in ordered]
        for n, ed in enumerate(ordered):
            it = QListWidgetItem(ed.doc_title)
            it.setFlags(it.flags() | Qt.ItemFlag.ItemIsUserCheckable)
            it.setCheckState(Qt.CheckState.Checked)
            it.setData(Qt.ItemDataRole.UserRole, n)          # index i `ordered` (överlever dra-och-släpp)
            lst.addItem(it)
        row = QHBoxLayout()
        row.addWidget(lst, 1)
        col = QVBoxLayout()
        for label, delta in (("Upp", -1), ("Ner", 1)):
            b = QPushButton(label)
            b.clicked.connect(lambda _c=False, d=delta: self._move_export_row(lst, d))
            col.addWidget(b)
        col.addStretch(1)
        row.addLayout(col)
        lay.addLayout(row)
        btns = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        btns.accepted.connect(dlg.accept)
        btns.rejected.connect(dlg.reject)
        lay.addWidget(btns)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        chosen = self._chosen_chapters(lst, ordered)
        if not chosen:
            return
        path, _ = QFileDialog.getSaveFileName(
            self, "Exportera manus", "",
            "Word (*.docx);;OpenDocument (*.odt);;PDF (*.pdf);;Markdown (*.md);;HTML (*.html);;Ren text (*.txt)"
        )
        if not path:
            return
        try:
            export_manuscript(chosen, path)
            self.status_bar.showMessage(f"Exporterade {len(chosen)} kapitel till {os.path.basename(path)}.", 6000)
        except Exception as e:
            QMessageBox.critical(self, "Fel vid export", str(e))

    def set_word_goal_dialog(self):
        ed = self.active_editor_tab()
        if ed is None:
            return
        goal, ok = QInputDialog.getInt(self, "Ordmål", f"Ordmål för \"{ed.doc_title}\" (0 = inget mål):",
                                       ed.word_goal, 0, 10_000_000, 100)
        if ok:
            ed.set_word_goal(goal)
            self._update_status_bar()

    def toggle_spellcheck(self, on: bool):
        for ed in self.editor_tabs:
            if on and not ed.set_spellcheck(True):
                self.act_spell.setChecked(False)
                QMessageBox.information(
                    self, "Stavningskontroll saknas",
                    "Stavningskontroll kräver paketet pyenchant och en svensk ordlista (hunspell sv_SE).")
                return
            if not on:
                ed.set_spellcheck(False)
        self._spell_on = on

    def _clear_all_doc_and_board_tabs(self):
        for i in reversed(range(self.tabs.count())):
            w = self.tabs.widget(i)
            if w != self.tag_tab:
                self.tabs.removeTab(i)
        for w in self._all_doc_widgets():      # även stängda (dolda) flikar
            if isinstance(w, PdfTab):
                w.close_document()
            w.deleteLater()
        self.categories = []
        self._tree_expanded = {}
        self._asset_cache.clear()
        self.editor_tabs.clear()
        self.board_tabs.clear()
        self.pdf_tabs.clear()

    def new_project(self):
        if not self._confirm_discard_changes("skapar ett nytt projekt"):
            return
        self._loading_state = True
        self._clear_all_doc_and_board_tabs()
        self._closed_tabs.clear()
        self.tag_notes = {}
        self.defined_tags = []
        self.inbox_panel.set_data([])
        self._update_inbox_button()
        self.add_editor_tab("Kapitel 1", switch_to=True)
        self.add_board_tab("Tavla 1", switch_to=False)
        self._apply_ui_state(None)
        self.tabs.setCurrentIndex(0)
        self._loading_state = False

        self.current_project_path = None
        self.tag_tab.refresh_view()
        self.refresh_nav_tree()
        self.clear_search()
        self._mark_clean()

    def save_project(self):
        if self.current_project_path:
            self._write_project_file(self.current_project_path)
        else:
            self.save_project_as()

    def save_project_as(self):
        file_path, _ = QFileDialog.getSaveFileName(
            self, "Spara projekt", "",
            "Skrivprojekt (*.cwproj)"
        )
        if file_path:
            if not os.path.splitext(file_path)[1]:
                file_path += ".cwproj"
            self._write_project_file(file_path)

    def _write_project_file(self, file_path):
        try:
            sink = AssetSink()
            data = self._collect_project_data(sink)
            write_project_file(file_path, data, sink.blobs)
            self.current_project_path = file_path
            self._mark_clean()
            self._discard_recovery()
        except Exception as e:
            QMessageBox.critical(self, "Fel vid sparning", f"Kunde inte spara projektet: {e}")

    def open_project(self):
        if not self._confirm_discard_changes("öppnar ett annat projekt"):
            return
        file_path, _ = QFileDialog.getOpenFileName(
            self, "Öppna projekt", "",
            "Skrivprojekt (*.cwproj *.json);;Alla filer (*)"
        )
        if not file_path:
            return
        self._load_project_file(file_path)

    def activate_from_outside(self):
        self.showNormal() if self.isMinimized() else self.show()
        self.raise_()
        self.activateWindow()

    def open_project_path(self, file_path: str) -> bool:
        """Öppnar en projektfil som angetts utifrån (dubbelklick i Utforskaren, andra instansen, macOS)."""
        file_path = os.path.abspath(file_path)
        self.showNormal() if self.isMinimized() else self.show()
        self.raise_()
        self.activateWindow()
        if not os.path.isfile(file_path):
            QMessageBox.warning(self, "Öppna projekt", f"Filen finns inte:\n{file_path}")
            return False
        if not self._confirm_discard_changes("öppnar ett annat projekt"):
            return False
        return self._load_project_file(file_path)

    def open_image_to_latex(self):
        dlg = FormulaImageDialog(self)
        # finns en bild i urklipp redan, läs den direkt
        if not QApplication.clipboard().image().isNull():
            QTimer.singleShot(0, dlg.paste_image)
        dlg.exec()
        latex = dlg.use_latex
        if not latex:
            return
        w = self.tabs.currentWidget()
        if isinstance(w, EditorTab):
            w.editor.insert_formula_dialog(latex)
        elif isinstance(w, BoardTab):
            w.view.new_formula_dialog(None, latex)
        else:
            QApplication.clipboard().setText(latex)
            self.statusBar().showMessage("LaTeX-koden kopierades. Öppna en text eller en tavla för att infoga den.", 5000)

    def _load_project_file(self, file_path: str, remember_path: bool = True) -> bool:
        try:
            project_data = read_project_file(file_path)

            self._loading_state = True
            self._clear_all_doc_and_board_tabs()
            self._closed_tabs.clear()
            notes = project_data.get("tag_notes")
            self.tag_notes = {str(k): str(v) for k, v in notes.items()} if isinstance(notes, dict) else {}
            dt = project_data.get("defined_tags")
            self.defined_tags = _unique_tags(",".join(str(x) for x in dt)) if isinstance(dt, list) else []
            self.inbox_panel.set_data(project_data.get("inbox"))
            self._update_inbox_button()

            if "editors" in project_data and isinstance(project_data["editors"], list):
                for idx, ed_data in enumerate(project_data["editors"]):
                    ed = self.add_editor_tab(ed_data.get("title", f"Kapitel {idx + 1}"), switch_to=False)
                    ed.load_data(ed_data)
            elif "editor" in project_data:
                ed = self.add_editor_tab("Kapitel 1", switch_to=False)
                ed.load_data(project_data["editor"])
            if not self.editor_tabs:
                self.add_editor_tab("Kapitel 1", switch_to=False)

            if "boards" in project_data and isinstance(project_data["boards"], list):
                for idx, b_data in enumerate(project_data["boards"]):
                    bt = self.add_board_tab(b_data.get("title", f"Tavla {idx + 1}"), switch_to=False)
                    bt.load_data(b_data)
            elif "board" in project_data:
                bt = self.add_board_tab("Tavla 1", switch_to=False)
                bt.load_data(project_data["board"])
            if not self.board_tabs:
                self.add_board_tab("Tavla 1", switch_to=False)

            if isinstance(project_data.get("pdfs"), list):
                for idx, p_data in enumerate(project_data["pdfs"]):
                    pt = self.add_pdf_tab(p_data.get("title", f"PDF {idx + 1}"), switch_to=False)
                    pt.load_data(p_data)

            self.link_mgr.prune()               # länkar vars mål saknas rensas bort
            seen_uids = set()
            for w in self._all_doc_widgets():   # skydd mot kopierade projekt med dubbla id
                while not w.uid or w.uid in seen_uids:
                    w.uid = str(uuid.uuid4())
                seen_uids.add(w.uid)
            cats = project_data.get("categories")
            self.categories = []
            if isinstance(cats, list):
                known = {self._uid_of(w) for w in self._all_doc_widgets()}
                for c in cats:
                    if isinstance(c, dict) and c.get("id"):
                        self.categories.append({
                            "id": str(c["id"]), "name": str(c.get("name", "Kategori")),
                            "members": [u for u in c.get("members", []) if u in known],
                            "parent": str(c["parent"]) if c.get("parent") else None,
                        })
                ids = {c["id"] for c in self.categories}
                for c in self.categories:                       # skydd mot trasiga/cirkulära överkategorier
                    if c["parent"] not in ids or c["parent"] == c["id"]:
                        c["parent"] = None
                for c in self.categories:
                    seen, cur = set(), c
                    while cur is not None and cur["parent"] is not None:
                        if cur["id"] in seen:
                            cur["parent"] = None
                            break
                        seen.add(cur["id"])
                        cur = self._category_by_id(cur["parent"])
            self._apply_ui_state(project_data.get("ui"))
            if self.tabs.currentIndex() < 0 or self.tabs.currentWidget() is None:
                self.tabs.setCurrentIndex(0)
            self._loading_state = False

            if remember_path:
                self.current_project_path = file_path
            self.tag_tab.refresh_view()
            self.refresh_nav_tree()
            self.clear_search()
            self._mark_clean()
            self._update_reopen_action()
            self.tabs.relayout_tabs()
            QTimer.singleShot(0, self.tabs.relayout_tabs)
            QTimer.singleShot(250, self.tabs.relayout_tabs)
            return True
        except Exception as e:
            self._loading_state = False
            QMessageBox.critical(self, "Fel vid laddning", f"Kunde inte öppna projektet: {e}")
            return False


def resource_path(name: str) -> str:
    """Hittar filer som ligger bredvid programmet – fungerar både som skript och som kompilerad exe."""
    base = getattr(sys, "_MEIPASS", None) or os.path.dirname(os.path.abspath(__file__))
    return os.path.join(base, name)


def load_app_icon() -> QIcon:
    for name in ("einstein.ico", "einstein.png"):
        path = resource_path(name)
        if os.path.exists(path):
            return QIcon(path)
    return QIcon()


def install_exception_guard():
    """Ett oväntat fel i en Qt-slot får inte stänga programmet utan förvarning:
    felet loggas, ett meddelande visas och en återställningskopia sparas."""
    import traceback
    import faulthandler
    log_dir = os.environ.get("CWP_RECOVERY_DIR") or os.path.join(os.path.expanduser("~"), ".completewriterpro")
    log_path = os.path.join(log_dir, "error.log")
    try:
        os.makedirs(log_dir, exist_ok=True)
        if os.path.isfile(log_path) and os.path.getsize(log_path) > 256 * 1024:
            os.replace(log_path, log_path + ".old")     # håll felloggen liten
        faulthandler.enable(open(log_path, "a", encoding="utf-8"))
    except Exception:
        pass
    shown = {"n": 0}

    def hook(exc_type, exc, tb):
        text = "".join(traceback.format_exception(exc_type, exc, tb))
        try:
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"\n[{time.strftime('%Y-%m-%d %H:%M:%S')}]\n{text}")
        except Exception:
            pass
        sys.stderr.write(text)
        app_ = QApplication.instance()
        if app_ is None or shown["n"] >= 3:
            return
        shown["n"] += 1
        for w in app_.topLevelWidgets():
            if isinstance(w, MainWindow):
                try:
                    w._autosave(force=True)
                except Exception:
                    pass
        QMessageBox.warning(
            None, "Ett fel uppstod",
            "Något gick fel, men programmet fortsätter köra. Dina ändringar har autosparats som en "
            "återställningskopia.\n\nSpara gärna projektet nu.\n\n"
            f"Detaljer: {exc_type.__name__}: {exc}\nLogg: {log_path}")
    sys.excepthook = hook


PROJECT_EXTS = (".cwproj", ".json")


def project_path_from_args(args) -> str | None:
    """Första argumentet som pekar på en befintlig projektfil (Windows skickar den som %1)."""
    for a in args:
        if a and not a.startswith("-") and a.lower().endswith(PROJECT_EXTS) and os.path.isfile(a):
            return os.path.abspath(a)
    return None


def _instance_server_name() -> str:
    user = re.sub(r"[^A-Za-z0-9_.-]", "_", os.environ.get("USERNAME") or os.environ.get("USER") or "user")
    return f"CompleteWriterPro-{user}"


def send_to_running_instance(path: str | None, timeout_ms: int = 1500) -> bool:
    """Försöker lämna över till ett redan körande program. True = någon tog emot och vi ska avsluta."""
    if QLocalSocket is None:
        return False
    sock = QLocalSocket()
    sock.connectToServer(_instance_server_name())
    if not sock.waitForConnected(timeout_ms):
        return False
    payload = json.dumps({"open": path}).encode("utf-8") + b"\n"
    sock.write(payload)
    sock.flush()
    sock.waitForBytesWritten(timeout_ms)
    sock.waitForReadyRead(timeout_ms)       # kvittensen visar att den andra sidan lever
    sock.disconnectFromServer()
    return True


class InstanceServer:
    """Lyssnar efter nya starter av programmet och skickar vidare filen till huvudfönstret."""

    def __init__(self, window):
        self.window = window
        self.server = None
        if QLocalServer is None:
            return
        name = _instance_server_name()
        QLocalServer.removeServer(name)         # ta bort kvarglömd socket efter en krasch
        srv = QLocalServer()
        srv.setSocketOptions(QLocalServer.SocketOption.UserAccessOption)
        if srv.listen(name):
            srv.newConnection.connect(self._on_connection)
            self.server = srv

    def _on_connection(self):
        while self.server is not None and self.server.hasPendingConnections():
            sock = self.server.nextPendingConnection()
            sock.readyRead.connect(lambda s=sock: self._read(s))
            sock.disconnected.connect(sock.deleteLater)
            if sock.bytesAvailable():
                self._read(sock)

    def _read(self, sock):
        try:
            raw = bytes(sock.readAll()).decode("utf-8", "replace").strip()
            sock.write(b"ok\n")
            sock.flush()
            if not raw:
                return
            msg = json.loads(raw.splitlines()[0])
        except Exception:
            return
        path = msg.get("open") if isinstance(msg, dict) else None
        # Skjuts upp så att eventuella öppna dialogrutor hinner färdigt.
        if path:
            QTimer.singleShot(0, lambda: self.window.open_project_path(path))
        else:
            QTimer.singleShot(0, self.window.activate_from_outside)


class WriterApp(QApplication):
    """Tar emot QFileOpenEvent (macOS) och lämnar filen till huvudfönstret."""

    def __init__(self, argv):
        super().__init__(argv)
        self.file_open_handler = None
        self.pending_open: str | None = None

    def event(self, e):
        if e.type() == QEvent.Type.FileOpen:
            path = e.file()
            if path:
                if self.file_open_handler is not None:
                    self.file_open_handler(path)
                else:
                    self.pending_open = path
            return True
        return super().event(e)


if __name__ == "__main__":
    install_exception_guard()
    if sys.platform == "win32":
        try:    # egen app-identitet så att aktivitetsfältet visar vår ikon
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("CompleteWriterPro.App")
        except Exception:
            pass
    start_path = project_path_from_args(sys.argv[1:])
    app = WriterApp(sys.argv)
    # Körs programmet redan? Lämna över filen dit och avsluta (en instans i taget per användare).
    if send_to_running_instance(start_path):
        sys.exit(0)
    app.setWindowIcon(load_app_icon())
    app.setStyleSheet(REFINED_DARK_STYLESHEET)
    window = MainWindow()
    window.setWindowIcon(load_app_icon())
    instance_server = InstanceServer(window)
    app.file_open_handler = window.open_project_path
    start_path = start_path or app.pending_open
    if start_path:
        window._skip_recovery = True
    window.show()
    if start_path:
        QTimer.singleShot(0, lambda: window.open_project_path(start_path))
    sys.exit(app.exec())