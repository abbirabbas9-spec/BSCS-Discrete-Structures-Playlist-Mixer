"""
Tunion  -  Discrete Structures project
======================================
(Tunion = tune + union: the union of everyone's music taste.)
Each person's music taste is a SET of songs. The program uses set operations
to find what people share, what only one person likes, and builds a fair
"compromise playlist".

Discrete structures used
  - Set                       : a person's songs (no repeated elements)
  - Intersection  A & B       : songs in both sets      (A ∩ B)
  - Union         A | B       : every different song    (A ∪ B)
  - Difference    A - B       : songs only in A         (A − B)
  - Cardinality   len(A)      : number of songs         (|A|)
  - Jaccard index |A∩B|/|A∪B| : similarity of two tastes
  - Venn diagram              : every region = songs in exactly those sets

Run:   python tunion.py
Needs: Python 3 only (Tkinter comes with it, nothing to install).
       Sound: on Windows, mp3 and wav play with nothing to install.
       Optional: pip install pygame   (adds ogg and flac)

Folders next to this file
  songs/            the song files. Name them  Title - Artist.mp3  (or .wav)
  data/people.json  the people and their song lists. Saved automatically.

How the graphics work: icons, badges, buttons and bars are drawn by a tiny
built-in renderer with smooth (anti-aliased) edges, so nothing looks jagged
on any screen. Tip: click any song to "play" it (playback is simulated).
"""

import base64
import hashlib
import json
import math
import os
import re
import shutil
import struct
import subprocess
import sys
import tkinter as tk
import wave
import zlib
from collections import Counter
from pathlib import Path
from itertools import combinations
from tkinter import ttk, filedialog, messagebox, font as tkfont

LETTERS = "ABCDEF"
MAX_PEOPLE = 6

# ---- Colour themes (press the Theme button in the sidebar to switch) ----
THEMES = {
    "neon": {
        "name": "Neon Nights",
        "BG": "#05010F", "PANEL": "#0C0620", "CARD": "#160C34", "HOVER": "#241652",
        "LINE": "#3C2686", "TRACK": "#2B1A61", "TEXT": "#F4F0FF", "MUTED": "#AA9EE4",
        "ACCENT": "#F0188A", "ACCENT_HOVER": "#F452A7", "ACCENT_TEXT": "#FFFFFF",
        "FORMULA": "#F45DAD", "HEAD_TOP": "#4B1BC9",
        "PERSON_COLORS": ["#00E5FF", "#FF2E97", "#B6FF3B", "#FFB020", "#9B6BFF", "#FF5A5A"],
        "ART": [("#027E93", "#FF2E97"), ("#8E1A5A", "#B6FF3B"), ("#668D27", "#FFB020"), ("#8E6118", "#9B6BFF"), ("#4B1BC9", "#F0188A"), ("#920F59", "#00E5FF"), ("#4B1BC9", "#00E5FF"), ("#027387", "#F0188A")],
        "WHITE_BTN": "#FCFAFF", "WHITE_HOVER": "#F9BBDE", "GHOST_HOVER": "#45396E",
        "CHIP_HOVER": "#45396E", "CHIP_ON": "#00E5FF", "CHIP_TEXT": "#031219", "CHIP_ON_HOVER": "#38EBFF",
        "SCROLL_ACTIVE": "#9F1E88", "SELECT_BG": "#78115B", "ARROW_BG": "#241652",
        "SUB_TEXT": "#E5E0FA", "DIM": "#58507A",
        "LOGO": ("#4B1BC9", "#F0188A", "#FFFFFF", "#00E5FF"),
    },
    "sunset": {
        "name": "Sunset Blaze",
        "BG": "#0B0510", "PANEL": "#160A1F", "CARD": "#22112F", "HOVER": "#341B46",
        "LINE": "#56296C", "TRACK": "#3F1E51", "TEXT": "#FFF4EA", "MUTED": "#D2AAC2",
        "ACCENT": "#FF7A2F", "ACCENT_HOVER": "#FF9B63", "ACCENT_TEXT": "#1E0A02",
        "FORMULA": "#FFA26D", "HEAD_TOP": "#8A1F5C",
        "PERSON_COLORS": ["#FF7A2F", "#FF3D8B", "#FFD43B", "#B26BFF", "#3DD6FF", "#3DE08A"],
        "ART": [("#914521", "#FF3D8B"), ("#912454", "#FFD43B"), ("#917728", "#B26BFF"), ("#673D93", "#3DD6FF"), ("#8A1F5C", "#FF7A2F"), ("#9D4B23", "#E0306E"), ("#8A1F5C", "#E0306E"), ("#761A3F", "#FF7A2F")],
        "WHITE_BTN": "#FFFCF9", "WHITE_HOVER": "#FFD8C0", "GHOST_HOVER": "#543E60",
        "CHIP_HOVER": "#543E60", "CHIP_ON": "#E0306E", "CHIP_TEXT": "#FFFFFF", "CHIP_ON_HOVER": "#E75E8E",
        "SCROLL_ACTIVE": "#B3564A", "SELECT_BG": "#85402F", "ARROW_BG": "#341B46",
        "SUB_TEXT": "#F6E5E2", "DIM": "#6E5869",
        "LOGO": ("#8A1F5C", "#FF7A2F", "#FFFFFF", "#E0306E"),
    },
    "cherry": {
        "name": "Cherry Noir",
        "BG": "#030304", "PANEL": "#0D0D12", "CARD": "#181820", "HOVER": "#272731",
        "LINE": "#3A3A48", "TRACK": "#2B2B36", "TEXT": "#F6F6F8", "MUTED": "#9E9EB0",
        "ACCENT": "#FF1F4B", "ACCENT_HOVER": "#FF5778", "ACCENT_TEXT": "#FFFFFF",
        "FORMULA": "#FF6281", "HEAD_TOP": "#6A0A22",
        "PERSON_COLORS": ["#FF1F4B", "#3DE0B5", "#FFB830", "#6B9BFF", "#FF6B8A", "#D0D0DC"],
        "ART": [("#8E122B", "#3DE0B5"), ("#237D65", "#FFB830"), ("#8E671C", "#6B9BFF"), ("#3C578E", "#FF6B8A"), ("#6A0A22", "#FF1F4B"), ("#9A142F", "#E4E4EC"), ("#6A0A22", "#E4E4EC"), ("#747478", "#FF1F4B")],
        "WHITE_BTN": "#FCFCFD", "WHITE_HOVER": "#FDBECB", "GHOST_HOVER": "#484851",
        "CHIP_HOVER": "#484851", "CHIP_ON": "#E4E4EC", "CHIP_TEXT": "#0A0A0F", "CHIP_ON_HOVER": "#EAEAF0",
        "SCROLL_ACTIVE": "#A62B4A", "SELECT_BG": "#801B33", "ARROW_BG": "#272731",
        "SUB_TEXT": "#E4E4EA", "DIM": "#50505A",
        "LOGO": ("#6A0A22", "#FF1F4B", "#FFFFFF", "#E4E4EC"),
    },
    "navy": {
        "name": "Midnight Coral",
        "BG": "#030A1A", "PANEL": "#08142B", "CARD": "#0F2142", "HOVER": "#193259",
        "LINE": "#2A4A80", "TRACK": "#1E3864", "TEXT": "#F7F3E8", "MUTED": "#92AAD2",
        "ACCENT": "#FF6B5E", "ACCENT_HOVER": "#FF9086", "ACCENT_TEXT": "#1A0706",
        "FORMULA": "#FF978E", "HEAD_TOP": "#14449C",
        "PERSON_COLORS": ["#FF6B5E", "#FFD84D", "#4DA3FF", "#3DE0C0", "#C58BFF", "#F3E9CF"],
        "ART": [("#8E3F3F", "#FFD84D"), ("#8E7B36", "#4DA3FF"), ("#2C5E98", "#3DE0C0"), ("#238075", "#C58BFF"), ("#14449C", "#FF6B5E"), ("#9A4443", "#2468E8"), ("#14449C", "#2468E8"), ("#143981", "#FF6B5E")],
        "WHITE_BTN": "#FDFBF8", "WHITE_HOVER": "#FED3CD", "GHOST_HOVER": "#3D5170",
        "CHIP_HOVER": "#3D5170", "CHIP_ON": "#2468E8", "CHIP_TEXT": "#FFFFFF", "CHIP_ON_HOVER": "#5489ED",
        "SCROLL_ACTIVE": "#9F5C6D", "SELECT_BG": "#7B424F", "ARROW_BG": "#193259",
        "SUB_TEXT": "#E3E4E4", "DIM": "#4A5A76",
        "LOGO": ("#14449C", "#FF6B5E", "#FFFFFF", "#2468E8"),
    },
    "crimson": {
        "name": "Crimson Depth",
        "BG": "#0A0310", "PANEL": "#14061C", "CARD": "#220B2E", "HOVER": "#341441",
        "LINE": "#5E2470", "TRACK": "#431952", "TEXT": "#FFF1F6", "MUTED": "#D0A2C8",
        "ACCENT": "#FF2D55", "ACCENT_HOVER": "#FF6280", "ACCENT_TEXT": "#FFFFFF",
        "FORMULA": "#FFD36B", "HEAD_TOP": "#D91440",
        "PERSON_COLORS": ["#FF2D55", "#FFB14A", "#3DE0B5", "#B26BFF", "#5CA8FF", "#FF8AD0"],
        "ART": [("#FF1F4B", "#FFB14A"), ("#B5146E", "#FF8AD0"), ("#6B1FC9", "#5CA8FF"), ("#FF2D55", "#B26BFF"), ("#FFB14A", "#FF8AD0"), ("#2634D6", "#3DE0B5"), ("#D91440", "#FFE066"), ("#B26BFF", "#3DE0B5")],
        "WHITE_BTN": "#FFFBFC", "WHITE_HOVER": "#FFC1CD", "GHOST_HOVER": "#54375E",
        "CHIP_HOVER": "#54375E", "CHIP_ON": "#FFB14A", "CHIP_TEXT": "#2A1200", "CHIP_ON_HOVER": "#FFC272",
        "SCROLL_ACTIVE": "#B72961", "SELECT_BG": "#851A40", "ARROW_BG": "#341441",
        "SUB_TEXT": "#F6E1ED", "DIM": "#6D526C",
        "LOGO": ("#FF1F4B", "#FFB14A", "#FFFFFF", "#B26BFF"),
        "HEAD_STOPS": ["#D91440", "#B5146E", "#6B1FC9", "#2634D6"],
        "TAB_COLORS": ["#FFB14A", "#FF4D7D", "#B26BFF", "#3DE0D0", "#5CA8FF", "#FFE066"],
    },
    "burgundy": {
        "name": "Velvet Orchid",
        "BG": "#07030C", "PANEL": "#120719", "CARD": "#1F0E2B", "HOVER": "#301843",
        "LINE": "#532A6A", "TRACK": "#3C1D4E", "TEXT": "#FBF1FF", "MUTED": "#C1A1D2",
        "ACCENT": "#D946EF", "ACCENT_HOVER": "#E274F3", "ACCENT_TEXT": "#FFFFFF",
        "FORMULA": "#E47EF4", "HEAD_TOP": "#6B1A8C",
        "PERSON_COLORS": ["#D946EF", "#FFC857", "#5EE0FF", "#FF7AA8", "#8B7BFF", "#F0DDF7"],
        "ART": [("#7A2889", "#FFC857"), ("#8F6F35", "#5EE0FF"), ("#377D92", "#FF7AA8"), ("#8F4462", "#8B7BFF"), ("#6B1A8C", "#D946EF"), ("#852B94", "#FFC857"), ("#6B1A8C", "#FFC857"), ("#836632", "#D946EF")],
        "WHITE_BTN": "#FEFBFF", "WHITE_HOVER": "#F4C8FB", "GHOST_HOVER": "#503B61",
        "CHIP_HOVER": "#503B61", "CHIP_ON": "#FFC857", "CHIP_TEXT": "#241600", "CHIP_ON_HOVER": "#FFD47C",
        "SCROLL_ACTIVE": "#9D39B3", "SELECT_BG": "#732783", "ARROW_BG": "#301843",
        "SUB_TEXT": "#EFE1F6", "DIM": "#64526F",
        "LOGO": ("#6B1A8C", "#D946EF", "#FFFFFF", "#FFC857"),
    },
    "lime": {
        "name": "Lime Rush",
        "BG": "#08071A", "PANEL": "#100E26", "CARD": "#1A1738", "HOVER": "#2A2552",
        "LINE": "#4A4390", "TRACK": "#342F68", "TEXT": "#FAFAF5", "MUTED": "#AEA8DC",
        "ACCENT": "#C8FF2E", "ACCENT_HOVER": "#D6FF62", "ACCENT_TEXT": "#0C1200",
        "FORMULA": "#D8FF6D", "HEAD_TOP": "#2F3BFF",
        "PERSON_COLORS": ["#C8FF2E", "#FF7A2E", "#B79CFF", "#38D6FF", "#FF4D6D", "#FFE66B"],
        "ART": [("#7C2BFF", "#FF4D9D"), ("#2F3BFF", "#38D6FF"), ("#FF7A2E", "#FFE66B"), ("#C8FF2E", "#38D6FF"), ("#FF4D9D", "#FFE66B"), ("#7C2BFF", "#C8FF2E"), ("#FF4D6D", "#FF7A2E"), ("#38D6FF", "#B79CFF")],
        "WHITE_BTN": "#FEFEFC", "WHITE_HOVER": "#EFFEC2", "GHOST_HOVER": "#4B476C",
        "CHIP_HOVER": "#4B476C", "CHIP_ON": "#B79CFF", "CHIP_TEXT": "#14072E", "CHIP_ON_HOVER": "#C7B2FF",
        "SCROLL_ACTIVE": "#8FAA5A", "SELECT_BG": "#687F34", "ARROW_BG": "#2A2552",
        "SUB_TEXT": "#EBEAF0", "DIM": "#5B587B",
        "LOGO": ("#7C2BFF", "#C8FF2E", "#FFFFFF", "#FF4D9D"),
        "HEAD_STOPS": ["#2F3BFF", "#7C2BFF", "#D01C8B", "#FF5A2E"],
        "TAB_COLORS": ["#B79CFF", "#C8FF2E", "#FF7A2E", "#38D6FF", "#FF4D9D", "#FFE66B"],
    },
}
MAX_PLAYLIST = 24                      # longest playlist the mixer will make
THEME_ORDER = list(THEMES)             # order shown in the theme window
CURRENT_THEME = "neon"

FONT_CHOICES = ("Circular Std", "Montserrat", "Poppins", "Segoe UI",
                "Helvetica Neue", "Helvetica", "Arial")
TITLE_FONTS = ("Bahnschrift SemiBold", "Bahnschrift", "Montserrat ExtraBold", "Poppins ExtraBold",
               "Segoe UI Black", "Futura", "Avenir Next", "Trebuchet MS")
TAGLINE_FONTS = ("Segoe Script", "Brush Script MT", "Freestyle Script", "Century Gothic",
                 "Segoe UI Variable Display", "Segoe UI")
BRAND_FONTS = ("Copperplate Gothic Bold", "Bodoni MT Black", "Agency FB",
               "Berlin Sans FB Demi", "Century Gothic", "Bahnschrift SemiBold", "Segoe UI Black")

TABS = [("compromise", "Compromise mix"), ("everyone", "Shared by everyone"),
        ("shared2", "Shared by 2 or more"), ("unique", "Unique songs"),
        ("venn", "Venn diagram"), ("similarity", "Similarity")]

PEOPLE_NAMES = ["Ali", "Sara", "Hamza"]      # the 3 people Tunion starts with
# "Load sample" shares your song files between the 3 people in this repeating pattern,
# so every part of the Venn diagram has songs in it. (0 = Ali, 1 = Sara, 2 = Hamza)
SPLIT = [(0, 1, 2), (0, 1), (0, 2), (1, 2), (0,), (1,), (2,)]


# ----------------------------------------------------------------------
# PART 0: folders, song files and sound
# ----------------------------------------------------------------------

BASE = Path(__file__).resolve().parent
SONGS_DIR = BASE / "songs"                 # put your real song files here
DATA_FILE = BASE / "data" / "people.json"  # the people and their lists
SETTINGS_FILE = BASE / "data" / "settings.json"   # which theme you chose
AUDIO_EXT = (".wav", ".mp3", ".ogg", ".flac")

LIBRARY = {}        # song key (lower case)  ->  path of its file
LIB_NAMES = {}      # song key               ->  nice name  ("Title - Artist")
AUDIO = None        # the sound player, created when the window opens
_DUR = {}           # song key -> length in seconds (cached)


def norm(name):
    """Same rule parse_songs() uses, so a file name matches a song name."""
    return " ".join(name.split()).lower()


TIERS = [({}, {})]              # (exact names, simplified names) of the song files
LIB_COUNT = [0]                 # how many song files were found


def clean(name):
    """Simplify a name so small differences do not matter: capitals, symbols,
    brackets like (Official Video), a track number in front, & versus and."""
    t = name.lower().replace("&", " and ")
    t = re.sub(r"[\(\[].*?[\)\]]", " ", t)
    t = re.sub(r"^\d{1,2}[\s.\-_]+(?=\D)", "", t.strip())
    return " ".join(re.sub(r"[\W_]+", " ", t).split())


def pretty(stem):
    """A file name as a nice song name: no track number, no (Official Video)."""
    t = re.sub(r"[\(\[].*?[\)\]]", " ", stem.replace("_", " "))
    t = re.sub(r"^\d{1,2}[\s.\-_]+(?=\D)", "", t.strip())
    return " ".join(t.split())


def scan_library():
    """Read the songs/ folder (and any folders inside it). Every audio file is one song."""
    LIBRARY.clear()
    LIB_NAMES.clear()
    exact, alias = TIERS[0]
    exact.clear()
    alias.clear()
    LIB_COUNT[0] = 0
    if SONGS_DIR.is_dir():
        for f in sorted(SONGS_DIR.rglob("*"), key=lambda q: str(q).lower()):
            if f.is_file() and f.suffix.lower() in AUDIO_EXT:
                nice = pretty(f.stem)
                if not nice:
                    continue
                LIB_COUNT[0] += 1
                exact.setdefault(nice.lower(), f)
                alias.setdefault(clean(f.stem), f)
                if nice.lower() not in LIBRARY:
                    LIBRARY[nice.lower()] = f
                    LIB_NAMES[nice.lower()] = nice


def find_file(name):
    """The audio file for a song, or None. 'Title - Artist' is found even if the
    file is called 'Artist - Title', just 'Title', or has (Official Video) in it."""
    title, _, artist = name.partition(" - ")
    tries = [clean(name)]
    if artist:
        tries.append(clean(artist + " " + title))
    t = clean(title)
    for exact, alias in TIERS:
        if norm(name) in exact:
            return exact[norm(name)]
        for k in tries + [t]:
            if k in alias:
                return alias[k]
        if len(t) >= 4:
            for k, f in alias.items():
                if k.startswith(t + " "):
                    return f
    return None


def auto_sample():
    """The 3 starting people, filled from the song files that are in songs/."""
    songs = [LIB_NAMES[k] for k in sorted(LIB_NAMES)]
    lists = [[], [], []]
    for n, name in enumerate(songs):
        for who in SPLIT[n % len(SPLIT)]:
            lists[who].append(name)
    return [(PEOPLE_NAMES[i], "\n".join(lists[i])) for i in range(3)]


def audio_seconds(path):
    """Real length of a song file (None if it cannot be read)."""
    if str(path).lower().endswith(".wav"):
        try:
            with wave.open(str(path), "rb") as w:
                return w.getnframes() / w.getframerate()
        except Exception:
            return None
    return AUDIO.length(path) if AUDIO is not None else None


class Audio:
    """Plays real sound.
      1. pygame, if it is installed (wav, mp3, ogg, flac), else
      2. the Windows built-in player (MCI): mp3 and wav, nothing to install, else
      3. winsound (WAV only).
    If none of them works the app stays silent and only shows the progress bar."""

    def __init__(self):
        self.mode, self.pg, self.ws, self.mci_fn = "off", None, None, None
        try:
            import pygame
            pygame.mixer.init()
            self.pg, self.mode = pygame, "pygame"
            return
        except Exception:
            pass
        if sys.platform.startswith("win"):
            try:
                import ctypes
                fn = ctypes.windll.winmm.mciSendStringW
                self.mci_fn, self.mode = fn, "mci"
                return
            except Exception:
                pass
            try:
                import winsound
                self.ws, self.mode = winsound, "winsound"
            except Exception:
                pass

    # Windows MCI helper: send one text command, get (error_code, answer)
    def _mci(self, cmd):
        import ctypes
        buf = ctypes.create_unicode_buffer(255)
        err = self.mci_fn(cmd, buf, 254, 0)
        return err, buf.value

    @staticmethod
    def _mci_type(path):
        ext = str(path).lower()
        return "mpegvideo" if ext.endswith(".mp3") else "waveaudio" if ext.endswith(".wav") else None

    def play(self, path):
        self.stop()
        try:
            if self.mode == "pygame":
                self.pg.mixer.music.load(str(path))
                self.pg.mixer.music.play()
                return True
            if self.mode == "mci":
                kind = self._mci_type(path)
                if kind is None:
                    return False
                err, _ = self._mci(f'open "{path}" type {kind} alias tunion')
                if err:
                    return False
                err, _ = self._mci("play tunion")
                return not err
            if self.mode == "winsound" and str(path).lower().endswith(".wav"):
                self.ws.PlaySound(str(path), self.ws.SND_FILENAME | self.ws.SND_ASYNC)
                return True
        except Exception:
            pass
        return False

    def pause(self):
        if self.mode == "pygame":
            self.pg.mixer.music.pause()
        elif self.mode == "mci":
            self._mci("pause tunion")
        else:
            self.stop()

    def resume(self, path):
        """True if it carried on, False if it had to start again from 0:00."""
        if self.mode == "pygame":
            self.pg.mixer.music.unpause()
            return True
        if self.mode == "mci":
            err, _ = self._mci("resume tunion")
            if err:
                self._mci("play tunion")
            return True
        self.play(path)
        return False

    def seek(self, path, sec, playing):
        """Jump to `sec` seconds into the song. True if it worked.
        (Windows' plain-wav fallback cannot jump, so it returns False.)"""
        try:
            if self.mode == "pygame":
                self.pg.mixer.music.play(start=float(sec))
                if not playing:
                    self.pg.mixer.music.pause()
                return True
            if self.mode == "mci":
                self._mci("set tunion time format milliseconds")
                err, _ = self._mci(f"seek tunion to {int(sec * 1000)}")
                if err:
                    return False
                err, _ = self._mci("play tunion")
                if not err and not playing:
                    self._mci("pause tunion")
                return not err
        except Exception:
            pass
        return False

    def stop(self):
        try:
            if self.mode == "pygame":
                self.pg.mixer.music.stop()
            elif self.mode == "mci":
                self._mci("stop tunion")
                self._mci("close tunion")
            elif self.mode == "winsound":
                self.ws.PlaySound(None, self.ws.SND_PURGE)
        except Exception:
            pass

    def length(self, path):
        """Length of a song file in seconds, or None."""
        try:
            if self.mode == "pygame":
                return self.pg.mixer.Sound(str(path)).get_length()
            if self.mode == "mci":
                kind = self._mci_type(path)
                if kind is None:
                    return None
                err, _ = self._mci(f'open "{path}" type {kind} alias tunionlen')
                if err:
                    return None
                self._mci("set tunionlen time format milliseconds")
                err, ms = self._mci("status tunionlen length")
                self._mci("close tunionlen")
                return int(ms) / 1000 if not err and ms.isdigit() else None
        except Exception:
            pass
        return None


# ----------------------------------------------------------------------
# PART 1: the set logic (no GUI code here, so it is easy to explain/test)
# ----------------------------------------------------------------------

def parse_songs(text):
    """Turn text (one song per line) into a set of songs.

    Songs are compared ignoring capital letters and extra spaces.
    Returns (set_of_keys, {key: nice_name}, number_of_repeated_lines).
    A set cannot hold the same element twice, so repeats are dropped.
    """
    names = {}
    repeats = 0
    for line in text.splitlines():
        song = " ".join(line.split())
        if not song:
            continue
        key = song.lower()
        if key in names:
            repeats += 1
        else:
            names[key] = song
    return set(names), names, repeats


def analyse(texts):
    """Run all the set operations on the people's song lists."""
    parsed = [parse_songs(t) for t in texts]
    sets = [p[0] for p in parsed]
    display = {}
    for _, names, _ in parsed:
        for key, name in names.items():
            display.setdefault(key, name)
    n = len(sets)

    all_songs = set().union(*sets) if sets else set()                  # A ∪ B ∪ C
    shared_by_all = set.intersection(*sets) if n > 1 else set()        # A ∩ B ∩ C

    count = Counter()                       # in how many sets is each song?
    for s in sets:
        count.update(s)
    shared_2plus = {k for k, c in count.items() if c >= 2}             # in 2+ sets

    unique = []                                                        # A − (B ∪ C)
    for i, s in enumerate(sets):
        others = set().union(*(sets[j] for j in range(n) if j != i)) if n > 1 else set()
        unique.append(s - others)

    return {
        "sets": sets, "display": display, "count": count, "n": n,
        "repeats": [p[2] for p in parsed],
        "all": all_songs, "everyone": shared_by_all,
        "shared2": shared_2plus, "unique": unique,
    }


def jaccard(a, b):
    """Similarity of two sets: |A ∩ B| / |A ∪ B|  (0 to 1)."""
    union = a | b
    return len(a & b) / len(union) if union else 0.0


def venn_regions(sets, limit=3):
    """Split songs into Venn regions.

    Each region is named by exactly which sets contain the song, e.g.
    (0,) = only A, (0, 1) = A and B but not C, (0, 1, 2) = A ∩ B ∩ C.
    Only the first `limit` sets are used (a Venn diagram of more than
    three circles is hard to read).
    """
    use = sets[:limit]
    groups = {}
    for song in set().union(*use):
        key = tuple(i for i, s in enumerate(use) if song in s)
        groups.setdefault(key, set()).add(song)
    return groups


VENN_W, VENN_H = 560, 410      # drawing area (before screen scaling)


def venn_layout(n):
    """Circle centres, radius and label positions for 2 or 3 circles.

    Returns (radius, centres, region_spots, name_spots). Region spots are
    keyed like venn_regions(). For three circles the centres form an
    equilateral triangle whose side equals the radius.
    """
    cx = VENN_W / 2
    if n == 2:
        r, cy = 135, 215
        c = [(cx - 0.55 * r, cy), (cx + 0.55 * r, cy)]
        spots = {(0,): (c[0][0] - 0.5 * r, cy), (1,): (c[1][0] + 0.5 * r, cy), (0, 1): (cx, cy)}
        names = [(c[0][0], cy - r - 16), (c[1][0], cy - r - 16)]
        return r, c, spots, names
    r, cy = 118, 222
    k = r / math.sqrt(3)                       # centre of the triangle -> a corner
    c = [(cx - r / 2, cy + k / 2), (cx + r / 2, cy + k / 2), (cx, cy - k)]
    unit = [((x - cx) / k, (y - cy) / k) for x, y in c]
    spots = {(i,): (c[i][0] + unit[i][0] * 0.55 * r, c[i][1] + unit[i][1] * 0.55 * r) for i in range(3)}
    for pair, opposite in (((0, 1), 2), ((0, 2), 1), ((1, 2), 0)):
        spots[pair] = (cx + (cx - c[opposite][0]) * 1.37, cy + (cy - c[opposite][1]) * 1.37)
    spots[(0, 1, 2)] = (cx, cy)
    names = [(c[i][0] + unit[i][0] * (r + 18), c[i][1] + unit[i][1] * (r + 18)) for i in range(3)]
    return r, c, spots, names


VENN_BIG_W, VENN_BIG_H = 720, 580            # drawing area for 4, 5 and 6 shapes
# Shape settings found by a computer search so that (almost) every overlap shows:
# 4 ellipses show all 15 regions, 5 ellipses all 31, 6 ellipses 43 of the 63.
_FOUR = (1.2437, 0.5471, 0.4554, 0.1596, 0.3948, 0.1110, -0.1367, 0.4597)
_RING = {5: (1.2891, 0.8361, 0.2480, 2.7570), 6: (1.7815, 0.8158, 0.1286, 1.4190)}
_GEO = {}


def venn_geometry(n):
    """Ellipses for 4 to 6 people: outlines, label spots for every region that is
    big enough to write a number in, and where each person's name goes."""
    if n in _GEO:
        return _GEO[n]
    W, H = VENN_BIG_W, VENN_BIG_H
    unit = 0.5 * min(W, H) / 2.35
    if n == 4:
        a, b, p, q, th, r, s_, th2 = _FOUR
        raw = [(-p, q, a, b, th), (p, q, a, b, math.pi - th),
               (-r, s_, a, b, th2), (r, s_, a, b, math.pi - th2)]
    else:
        a, b, d, psi = _RING[n]
        raw = [(d * math.cos(2 * math.pi * k / n), d * math.sin(2 * math.pi * k / n), a, b,
                2 * math.pi * k / n + psi) for k in range(n)]
    shapes = [(W / 2 + x * unit, H / 2 + y * unit, a * unit, b * unit, th) for x, y, a, b, th in raw]

    def boundary(sh, steps=120):
        cx, cy, a, b, th = sh
        c, s_ = math.cos(th), math.sin(th)
        out = []
        for i in range(steps):
            t = 2 * math.pi * i / steps
            u, v = a * math.cos(t), b * math.sin(t)
            out.append((cx + u * c - v * s_, cy + u * s_ + v * c))
        return out

    polys = [[v for pt in boundary(sh) for v in pt] for sh in shapes]
    cs = [(math.cos(sh[4]), math.sin(sh[4])) for sh in shapes]
    pts, total = {}, 0
    for y in range(4, H, 4):
        for x in range(4, W, 4):
            key = []
            for i, (cx, cy, a, b, th) in enumerate(shapes):
                dx, dy = x - cx, y - cy
                u = dx * cs[i][0] + dy * cs[i][1]
                v = -dx * cs[i][1] + dy * cs[i][0]
                if (u / a) ** 2 + (v / b) ** 2 <= 1:
                    key.append(i)
            if key:
                total += 1
                pts.setdefault(tuple(key), []).append((x, y))
    spots = {}
    for key, lst in pts.items():
        if len(lst) >= 0.004 * total:                       # big enough to hold a number
            mx, my = sum(q[0] for q in lst) / len(lst), sum(q[1] for q in lst) / len(lst)
            spots[key] = min(lst, key=lambda q: (q[0] - mx) ** 2 + (q[1] - my) ** 2)
    names = []
    for sh in shapes:
        far = max(boundary(sh), key=lambda q: math.hypot(q[0] - W / 2, q[1] - H / 2))
        d = math.hypot(far[0] - W / 2, far[1] - H / 2) or 1
        x, y = far[0] + (far[0] - W / 2) / d * 26, far[1] + (far[1] - H / 2) / d * 16
        names.append((min(max(x, 70), W - 70), min(max(y, 16), H - 16)))
    _GEO[n] = {"polys": polys, "spots": spots, "names": names}
    return _GEO[n]


def compromise(result, length):
    """Fair playlist: songs liked by more people first, then unique songs
    added one person at a time (round robin) so nobody dominates."""
    display, count = result["display"], result["count"]
    ranked = sorted(result["shared2"], key=lambda k: (-count[k], display[k].lower()))
    playlist = ranked[:length]
    queues = [sorted(u, key=lambda k: display[k].lower()) for u in result["unique"]]
    while len(playlist) < length and any(queues):
        for q in queues:
            if q and len(playlist) < length:
                playlist.append(q.pop(0))
    return playlist


# ----------------------------------------------------------------------
# PART 2: a tiny anti-aliased renderer (shapes -> PNG -> Tk image)
# ----------------------------------------------------------------------

K = 1.0                      # screen scale, set when the window opens


def U(n):
    """Scale a size for high-DPI screens."""
    return max(1, int(round(n * K)))


def rgb(h):
    return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))


def mix(a, b, t):
    return tuple(x + (y - x) * t for x, y in zip(a, b))


def blend(c1, c2, t):
    """Hex colour between two hex colours."""
    return "#%02x%02x%02x" % tuple(round(v) for v in mix(rgb(c1), rgb(c2), t))


WHITE = (255, 255, 255)


def ink_on(color):
    """Black or white text, whichever is easier to read on this colour."""
    r, g, b = rgb(color)
    return "#12060A" if 0.299 * r + 0.587 * g + 0.114 * b > 150 else "#FFFFFF"


def load_theme_name():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as f:
            name = json.load(f).get("theme", "neon")
        return name if name in THEMES else "neon"
    except Exception:
        return "neon"


def save_theme_name(name):
    try:
        SETTINGS_FILE.parent.mkdir(parents=True, exist_ok=True)
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump({"theme": name}, f)
    except OSError:
        pass


def apply_theme(name):
    """Make every colour in the program follow the chosen theme."""
    global CURRENT_THEME, DARK, MUTED_RGB, BUTTONS, HEAD_STOPS, TAB_COLORS
    t = THEMES[name]
    CURRENT_THEME = name
    for key, value in t.items():
        if key not in ("name", "WHITE_BTN"):
            globals()[key if key != "LOGO" else "LOGO_COLORS"] = value
    DARK = rgb(t["ACCENT_TEXT"])
    MUTED_RGB = rgb(t["MUTED"])
    BUTTONS = {  # kind: (background, text colour, hover colour)
        "accent": (t["ACCENT"], t["ACCENT_TEXT"], t["ACCENT_HOVER"]),
        "white": (t.get("WHITE_BTN", "#FFFFFF"), "#05030F", t["WHITE_HOVER"]),
        "ghost": (t["HOVER"], t["TEXT"], t["GHOST_HOVER"]),
        "chip": (t["HOVER"], t["TEXT"], t["CHIP_HOVER"]),
        "chip_on": (t["CHIP_ON"], t.get("CHIP_TEXT", "#FFFFFF"), t["CHIP_ON_HOVER"]),
    }
    HEAD_STOPS = t.get("HEAD_STOPS")       # optional: colours across the header (left to right)
    TAB_COLORS = t.get("TAB_COLORS")       # optional: every tab lights up in its own colour
    for i, col in enumerate(TAB_COLORS or ()):
        BUTTONS[f"tab{i}"] = (col, ink_on(col), blend(col, "#FFFFFF", 0.25))
    _CACHE.clear()                       # pictures were drawn in the old colours


_CACHE = {}
HEAD_STOPS = TAB_COLORS = None
apply_theme(load_theme_name())


def rrect_sdf(x, y, w, h, r):
    """Signed distance to a rounded rectangle (negative inside)."""
    cx, cy, hx, hy = x + w / 2, y + h / 2, w / 2 - r, h / 2 - r

    def sdf(px, py):
        qx, qy = abs(px - cx) - hx, abs(py - cy) - hy
        return math.hypot(max(qx, 0), max(qy, 0)) + min(max(qx, qy), 0) - r
    return sdf


class Art:
    """A small RGBA picture. Every shape edge is smoothed using its distance
    to the edge, which is what removes the jagged 'tearing' look."""

    def __init__(self, w, h):
        self.w, self.h, self.clip = w, h, None
        self.p = [[0.0, 0.0, 0.0, 0.0] for _ in range(w * h)]

    def fill(self, sdf, color, box, alpha=1.0):
        x1, y1 = max(int(box[0]) - 1, 0), max(int(box[1]) - 1, 0)
        x2, y2 = min(int(box[2]) + 2, self.w), min(int(box[3]) + 2, self.h)
        graded, clip = callable(color), self.clip
        for y in range(y1, y2):
            py = y + 0.5
            for x in range(x1, x2):
                px = x + 0.5
                a = 0.5 - sdf(px, py)
                if a <= 0:
                    continue
                if clip:
                    c = 0.5 - clip(px, py)
                    if c <= 0:
                        continue
                    a = min(a, c)
                a = min(a, 1.0) * alpha
                r, g, b = color(px, py) if graded else color
                q = self.p[y * self.w + x]
                da = q[3]
                oa = a + da * (1 - a)
                keep = da * (1 - a)
                q[0] = (r * a + q[0] * keep) / oa
                q[1] = (g * a + q[1] * keep) / oa
                q[2] = (b * a + q[2] * keep) / oa
                q[3] = oa

    def rrect(self, x, y, w, h, r, color, alpha=1.0):
        self.fill(rrect_sdf(x, y, w, h, r), color, (x, y, x + w, y + h), alpha)

    def circle(self, cx, cy, r, color, alpha=1.0):
        self.fill(lambda x, y: math.hypot(x - cx, y - cy) - r, color,
                  (cx - r, cy - r, cx + r, cy + r), alpha)

    def ring(self, cx, cy, r, width, color, alpha=1.0):
        self.fill(lambda x, y: abs(math.hypot(x - cx, y - cy) - r) - width / 2, color,
                  (cx - r - width, cy - r - width, cx + r + width, cy + r + width), alpha)

    def line(self, x1, y1, x2, y2, width, color, alpha=1.0):
        dx, dy = x2 - x1, y2 - y1
        length = dx * dx + dy * dy or 1

        def sdf(px, py):
            t = max(0, min(1, ((px - x1) * dx + (py - y1) * dy) / length))
            return math.hypot(px - x1 - t * dx, py - y1 - t * dy) - width / 2
        self.fill(sdf, color, (min(x1, x2) - width, min(y1, y2) - width,
                               max(x1, x2) + width, max(y1, y2) + width), alpha)

    def ellipse(self, cx, cy, a, b, color, angle=0.0, alpha=1.0):
        ca, sa, m = math.cos(angle), math.sin(angle), min(a, b)

        def sdf(px, py):
            dx, dy = px - cx, py - cy
            return (math.hypot((dx * ca + dy * sa) / a, (-dx * sa + dy * ca) / b) - 1) * m
        big = max(a, b)
        self.fill(sdf, color, (cx - big, cy - big, cx + big, cy + big), alpha)

    def poly(self, pts, color, alpha=1.0):
        n = len(pts)

        def sdf(px, py):
            best, inside, j = 1e9, False, n - 1
            for i in range(n):
                xi, yi = pts[i]
                xj, yj = pts[j]
                if (yi > py) != (yj > py) and px < (xj - xi) * (py - yi) / (yj - yi) + xi:
                    inside = not inside
                ex, ey = xj - xi, yj - yi
                t = max(0, min(1, ((px - xi) * ex + (py - yi) * ey) / (ex * ex + ey * ey or 1)))
                best = min(best, math.hypot(px - xi - t * ex, py - yi - t * ey))
                j = i
            return -best if inside else best
        xs, ys = [p[0] for p in pts], [p[1] for p in pts]
        self.fill(sdf, color, (min(xs), min(ys), max(xs), max(ys)), alpha)

    def png_bytes(self):
        raw = bytearray()
        for y in range(self.h):
            raw.append(0)
            for x in range(self.w):
                r, g, b, a = self.p[y * self.w + x]
                raw += bytes((int(r + 0.5), int(g + 0.5), int(b + 0.5), int(a * 255 + 0.5)))

        def chunk(tag, data):
            body = tag + data
            return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)
        png = (b"\x89PNG\r\n\x1a\n"
               + chunk(b"IHDR", struct.pack(">IIBBBBB", self.w, self.h, 8, 6, 0, 0, 0))
               + chunk(b"IDAT", zlib.compress(bytes(raw), 6)) + chunk(b"IEND", b""))
        return png

    def photo(self):
        return tk.PhotoImage(data=base64.b64encode(self.png_bytes()))


def cached(key, build):
    """Draw each picture once, keep it alive, and reuse it."""
    if key not in _CACHE:
        _CACHE[key] = build().photo()
    return _CACHE[key]


def note(a, cx, cy, k, color, alpha=1.0):
    """An eighth note. k is its scale."""
    a.ellipse(cx - 4 * k, cy + 8 * k, 4.8 * k, 3.5 * k, color, -0.45, alpha)
    a.line(cx + 0.2 * k, cy + 7 * k, cx + 0.2 * k, cy - 12 * k, 2.4 * k, color, alpha)
    flag = ((0, -13), (4, -11.5), (8, -7), (9, -2), (7, 0.5), (5.5, -4), (3, -7), (0, -8))
    a.poly([(cx + k * px, cy + k * py) for px, py in flag], color, alpha)


def song_art(title, size):
    """Cover art for a song. The title picks the colours and one of six
    artworks, so each song always gets its own recognisable cover."""
    h = int(hashlib.md5(title.lower().encode("utf-8")).hexdigest(), 16)
    c1, c2 = rgb(ART[h % len(ART)][0]), rgb(ART[h % len(ART)][1])
    style, s = (h >> 8) % 6, size / 46
    a = Art(size, size)
    tile = rrect_sdf(0, 0, size, size, size * 0.24)
    a.fill(tile, lambda x, y: mix(c1, c2, (x + y) / (2 * size)), (0, 0, size, size))
    a.clip = tile                                           # nothing can leak outside the tile
    a.circle(0.2 * size, 0.1 * size, 0.5 * size, WHITE, 0.10)   # soft gloss
    light = mix(c2, WHITE, 0.55)
    if style == 0:                                          # sunset over stripes
        a.circle(23 * s, 18 * s, 11 * s, mix(c2, (255, 236, 170), 0.7))
        for y, t in ((29, 3.4), (34, 2.6), (39, 1.9)):
            a.rrect(-2 * s, y * s, 50 * s, t * s, t * s / 2, WHITE, 0.95)
    elif style == 1:                                        # equalizer bars
        for i in range(5):
            height = 10 + ((h >> (20 + i * 4)) & 15) * 1.5
            a.rrect((7.5 + i * 6.7) * s, (40 - height) * s, 4.8 * s, height * s, 2.4 * s, WHITE, 0.95)
        a.circle(36 * s, 10 * s, 5 * s, light, 0.9)
    elif style == 2:                                        # vinyl record
        a.circle(23 * s, 23 * s, 17.5 * s, (3, 4, 14))
        a.ring(23 * s, 23 * s, 13 * s, 0.9 * s, WHITE, 0.28)
        a.ring(23 * s, 23 * s, 9.5 * s, 0.9 * s, WHITE, 0.20)
        a.circle(23 * s, 23 * s, 6 * s, c2)
        a.circle(23 * s, 23 * s, 1.6 * s, WHITE)
    elif style == 3:                                        # sound ripples around a note
        for rad, al in ((19, 0.35), (14, 0.6), (9.5, 0.9)):
            a.ring(23 * s, 23 * s, rad * s, 1.8 * s, WHITE, al)
        note(a, 23 * s, 23 * s, 0.55 * s, WHITE)
    elif style == 4:                                        # mountains and a moon
        a.circle(33 * s, 12 * s, 4.5 * s, WHITE, 0.9)
        a.poly([(-2 * s, 42 * s), (14 * s, 16 * s), (32 * s, 42 * s)], (4, 8, 60), 0.45)
        a.poly([(14 * s, 46 * s), (30 * s, 22 * s), (50 * s, 46 * s)], WHITE, 0.95)
    else:                                                   # note on a white badge
        a.circle(23 * s, 23 * s, 16.5 * s, WHITE, 0.97)
        note(a, 23 * s, 23 * s, s, mix(c1, (0, 0, 0), 0.15))
        a.circle(9 * s, 10 * s, 2.2 * s, light, 0.9)
        a.circle(37 * s, 36 * s, 2.8 * s, light, 0.9)
    return a


def song_img(name, size):
    return cached(("song", name.lower(), size), lambda: song_art(name, size))


def blank_img(size):
    def build():
        a = Art(size, size)
        a.rrect(0, 0, size, size, size * 0.18, rgb(HOVER))
        note(a, size / 2, size / 2, size / 46, MUTED_RGB)
        return a
    return cached(("blank", size), build)


def draw_logo(size):
    """The Tunion logo: two overlapping circles (a set UNION, the maths part)
    with a music note in the middle (the tune part)."""
    c1, c2, ink, glow = (rgb(c) for c in LOGO_COLORS)     # the logo follows the theme colours
    a = Art(size, size)
    tile = rrect_sdf(0, 0, size, size, size * 0.22)
    a.fill(tile, lambda x, y: mix(c1, c2, (x + y) / (2 * size)), (0, 0, size, size))
    a.clip = tile
    a.circle(size * 0.9, size * 0.05, size * 0.5, glow, 0.28)
    a.circle(size * 0.08, size * 0.98, size * 0.4, glow, 0.16)
    r, cy = size * 0.27, size * 0.5
    for cx in (size * 0.37, size * 0.63):
        a.circle(cx, cy, r, ink, 0.22)
        a.ring(cx, cy, r, size * 0.03, ink, 0.95)
    note(a, size * 0.5, size * 0.5 + size * 0.01, size * 0.0125, ink)
    return a


def cover_img(size):
    return cached(("cover", size), lambda: draw_logo(size))


def avatar_img(i, size):
    def build():
        a = Art(size, size)
        a.circle(size / 2, size / 2, size / 2 - 0.5, rgb(PERSON_COLORS[i]))
        return a
    return cached(("avatar", i, size), build)


def pill_img(w, h, color):
    def build():
        a = Art(w, h)
        a.rrect(0, 0, w, h, h / 2, rgb(color))
        return a
    return cached(("pill", w, h, color), build)


def bar_img(w, h, fill_px, color):
    def build():
        a = Art(w, h)
        a.rrect(0, 0, w, h, h / 2, rgb(TRACK))
        if fill_px > 0:
            a.rrect(0, 0, max(h, fill_px), h, h / 2, rgb(color))
        return a
    return cached(("bar", w, h, fill_px, color), build)


def header_fade_img(h):
    """Transparent-to-panel fade laid over the header colours (1 picture, stretched sideways)."""
    def build():
        a, (r, g, b) = Art(2, h), rgb(PANEL)
        for y in range(h):
            al = min(1.0, (y / h) ** 0.8)
            for x in range(2):
                a.p[y * 2 + x] = [r, g, b, al]
        return a
    return cached(("hfade", h, PANEL), build)


def seek_bar_img(w, H, h, fill_px, color, knob):
    """The song line: a track, the played part, and a round knob to drag."""
    def build():
        a, y = Art(w, H), (H - h) / 2
        a.rrect(0, y, w, h, h / 2, rgb(TRACK))
        if fill_px > 0:
            a.rrect(0, y, max(h, fill_px), h, h / 2, rgb(color))
        if knob:
            r = H / 2 - 1
            kx = min(max(fill_px, r), w - r)
            a.circle(kx, H / 2, r, WHITE)
        return a
    return cached(("seekbar", w, H, h, fill_px, color, knob), build)


def venn_img(n, colors):
    """The overlapping translucent circles. colors = which person colour each circle gets."""
    def build():
        r, centres, _, _ = venn_layout(n)
        a = Art(U(VENN_W), U(VENN_H))
        for i, (x, y) in enumerate(centres):
            a.circle(U(x), U(y), U(r), rgb(PERSON_COLORS[colors[i]]), 0.34)
        for i, (x, y) in enumerate(centres):
            a.ring(U(x), U(y), U(r), U(2.2), rgb(PERSON_COLORS[colors[i]]), 0.95)
        return a
    return cached(("venn", n, tuple(colors), U(VENN_W)), build)


def controls_img(playing, w, h):
    """Previous, play/pause and next in one picture."""
    def build():
        a, sc, cx, cy = Art(w, h), h / 46, w / 2, h / 2
        ink = (5, 3, 15)                                    # always dark: it sits on a white circle
        a.circle(cx, cy, 20 * sc, WHITE)
        if playing:
            a.rrect(cx - 7 * sc, cy - 9 * sc, 5 * sc, 18 * sc, 1.2 * sc, ink)
            a.rrect(cx + 2 * sc, cy - 9 * sc, 5 * sc, 18 * sc, 1.2 * sc, ink)
        else:
            a.poly([(cx - 5 * sc, cy - 9 * sc), (cx - 5 * sc, cy + 9 * sc), (cx + 9 * sc, cy)], ink)
        for side in (-1, 1):                                # previous (-1) and next (+1)
            x = cx + side * w * 0.3
            a.rrect(x + side * 8 * sc - 1.2 * sc, cy - 8 * sc, 2.4 * sc, 16 * sc, 1, MUTED_RGB)
            a.poly([(x - side * 6 * sc, cy - 8 * sc), (x - side * 6 * sc, cy + 8 * sc),
                    (x + side * 7 * sc, cy)], MUTED_RGB)
        return a
    return cached(("controls", playing, w, h), build)


def big_play_img(playing, size):
    def build():
        a, c = Art(size, size), size / 2
        a.circle(c, c, c - 0.5, rgb(ACCENT))
        if playing:
            a.rrect(c - size * 0.18, c - size * 0.2, size * 0.13, size * 0.4, size * 0.03, DARK)
            a.rrect(c + size * 0.05, c - size * 0.2, size * 0.13, size * 0.4, size * 0.03, DARK)
        else:
            a.poly([(c - size * 0.12, c - size * 0.2), (c - size * 0.12, c + size * 0.2),
                    (c + size * 0.22, c)], DARK)
        return a
    return cached(("bigplay", playing, size), build)


def song_length(name):
    """Real length of the song file. If the song has no file, a pretend length
    (always the same for the same song)."""
    key = norm(name)
    path = find_file(name)
    if path:
        if (key, str(path)) not in _DUR:
            _DUR[(key, str(path))] = audio_seconds(path)
        if _DUR[(key, str(path))]:
            return _DUR[(key, str(path))]
    return 150 + int(hashlib.md5(name.lower().encode("utf-8")).hexdigest(), 16) % 110


def clock(seconds):
    return f"{int(seconds) // 60}:{int(seconds) % 60:02d}"


def split_song(name):
    """'Title - Artist'  ->  ('Title', 'Artist')."""
    if " - " in name:
        title, artist = name.split(" - ", 1)
        return title.strip(), artist.strip()
    return name, ""


def descendants(w):
    out = []
    for ch in w.winfo_children():
        out.append(ch)
        out += descendants(ch)
    return out


def pick_font(choices):
    available = set(tkfont.families())
    for name in choices:
        if name in available:
            return name
    return None


class ScrollArea(tk.Frame):
    """A frame that scrolls vertically. Put widgets into .inner"""

    def __init__(self, parent, bg):
        super().__init__(parent, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0)
        bar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)
        self.inner = tk.Frame(self.canvas, bg=bg)
        self.win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(self.win, width=e.width))


# ----------------------------------------------------------------------
# PART 3: the window (Tkinter)
# ----------------------------------------------------------------------

class PlaylistMixerApp:
    def __init__(self, root, keep_window=False):
        global K
        self.root = root
        K = max(1.0, root.winfo_fpixels("1i") / 96)
        root.title("Tunion")
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        w, h = min(int(1280 * K), sw - 60), min(int(820 * K), sh - 120)      # always fits the screen
        if not keep_window:                                                  # theme switch keeps the window
            root.geometry(f"{w}x{h}+{(sw - w) // 2}+{max((sh - h) // 2 - 20, 0)}")
        root.minsize(min(w, int(1000 * K)), min(h, int(620 * K)))
        root.configure(bg=BG)
        self._tick_job = None

        self.font = pick_font(FONT_CHOICES) or "Helvetica"
        self.title_font = pick_font(TITLE_FONTS)
        self.tagline_font = pick_font(TAGLINE_FONTS)
        self.brand_font = pick_font(BRAND_FONTS)
        self._style_ttk()
        try:
            root.iconphoto(True, cover_img(64))
        except tk.TclError:
            pass
        global AUDIO
        AUDIO = self.audio = Audio()
        self.audible, self.dialog, self.dialog_area = False, None, None
        self._mix_job = None
        self.venn_pick = None          # which people the Venn circles show (None = first 3)
        try:
            SONGS_DIR.mkdir(exist_ok=True)
        except OSError:
            pass
        scan_library()

        self.names, self.boxes, self.count_labels = [], [], []
        self.title_labels = []               # (label, song name) so the playing song turns rose
        self.last_result, self.last_people, self.last_playlist = None, [], []
        self.sub_text = "Add songs for each person, then press Mix playlists."
        self.now, self.elapsed, self.playing = None, 0, False

        root.grid_columnconfigure(1, weight=1)
        root.grid_rowconfigure(0, weight=1)
        root.grid_rowconfigure(1, minsize=U(92))
        self._build_sidebar()
        self._build_main()
        self._build_player()
        root.bind_all("<MouseWheel>", self._wheel)
        root.bind_all("<Button-4>", self._wheel)
        root.bind_all("<Button-5>", self._wheel)
        self.update_status()
        self.load_data()
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self._tick()

    # ---------- look and feel ----------
    def _style_ttk(self):
        st = ttk.Style()
        st.theme_use("clam")
        st.layout("Vertical.TScrollbar", [("Vertical.Scrollbar.trough", {
            "sticky": "ns", "children": [("Vertical.Scrollbar.thumb", {"expand": "1", "sticky": "nswe"})]})])
        st.configure("Vertical.TScrollbar", background=LINE, troughcolor=PANEL, bordercolor=PANEL,
                     lightcolor=LINE, darkcolor=LINE, relief="flat", arrowsize=U(10))
        st.map("Vertical.TScrollbar", background=[("active", SCROLL_ACTIVE)])

    def tf(self, size):
        """Font for song names and headings."""
        return (self.title_font, size) if self.title_font else (self.font, size, "bold")

    def tag_f(self, size=12):
        """Stylish cursive / display font for the app tagline."""
        if self.tagline_font in ("Segoe Script", "Brush Script MT", "Freestyle Script"):
            return (self.tagline_font, size)
        return (self.tagline_font, size, "italic") if self.tagline_font else (self.font, size, "italic")

    def brand_f(self, size=40):
        """Special signature display font for the TUNION app brand name."""
        return (self.brand_font, size, "bold") if self.brand_font else (self.title_font or self.font, size, "bold")

    def _button(self, parent, text, command, kind="ghost", bg=None):
        """Smooth pill button: a Label showing an anti-aliased pill picture."""
        bg = bg or PANEL
        f = tkfont.Font(family=self.font, size=10, weight="bold")
        w, h = f.measure(text) + U(38), U(36)
        st = {"kind": kind}
        b = tk.Label(parent, text=text, font=f, compound="center", bd=0, highlightthickness=0,
                     padx=0, pady=0, bg=bg, cursor="hand2",
                     image=pill_img(w, h, BUTTONS[kind][0]), fg=BUTTONS[kind][1])

        def paint(col):
            b.configure(image=pill_img(w, h, BUTTONS[st["kind"]][col]), fg=BUTTONS[st["kind"]][1])

        def set_kind(k):
            st["kind"] = k
            paint(0)
        b.set_kind = set_kind
        b.bind("<Button-1>", lambda e: command())
        b.bind("<Enter>", lambda e: paint(2))
        b.bind("<Leave>", lambda e: paint(0))
        return b

    def _avatar(self, parent, i, size=24, bg=None):
        return tk.Label(parent, image=avatar_img(i, U(size)), text=LETTERS[i], compound="center",
                        fg=ink_on(PERSON_COLORS[i]), bg=bg or PANEL, bd=0, highlightthickness=0, padx=0, pady=0,
                        font=(self.font, max(8, int(size * 0.4)), "bold"))

    def _bar(self, parent, frac, color, w=300, h=10, bg=None):
        W, H = U(w), U(h)
        return tk.Label(parent, image=bar_img(W, H, int(W * frac), color), bg=bg or CARD, bd=0)

    def _wheel(self, e):
        try:
            if e.widget.winfo_class() == "Text":
                return
            on_side = str(e.widget).startswith(str(self.side))
        except Exception:
            on_side = False
        step = -1 if e.num == 4 else 1 if e.num == 5 else (-1 if e.delta > 0 else 1)
        area = self.side_area if on_side else self.areas[self.current]
        if self.dialog_area is not None:
            area = self.dialog_area
        area.canvas.yview_scroll(step, "units")

    # ---------- sidebar: your library (the people) ----------
    def _build_sidebar(self):
        self.side = tk.Frame(self.root, bg=PANEL, width=U(340))
        self.side.grid(row=0, column=0, sticky="ns", padx=(8, 4), pady=(8, 4))
        self.side.pack_propagate(False)
        top = tk.Frame(self.side, bg=PANEL)
        top.pack(fill="x", padx=16, pady=(16, 8))
        tk.Label(top, image=cover_img(U(36)), bg=PANEL, bd=0).pack(side="left", padx=(0, 8))
        tk.Label(top, text="TUNION", bg=PANEL, fg=TEXT, font=self.brand_f(14)).pack(side="left")
        self._button(top, "+ Add person", self.add_person, "ghost").pack(side="right")
        foot = tk.Frame(self.side, bg=PANEL)
        foot.pack(side="bottom", fill="x", padx=16, pady=14)
        self.lib_label = tk.Label(foot, text="", bg=PANEL, fg=MUTED, anchor="w", justify="left",
                                  wraplength=U(300), font=(self.font, 9))
        self.lib_label.pack(fill="x", pady=(0, 8))
        row1 = tk.Frame(foot, bg=PANEL)
        row1.pack(fill="x")
        self._button(row1, "Load sample", self.load_sample).pack(side="left")
        self._button(row1, "Clear songs", self.clear_songs).pack(side="left", padx=8)
        row2 = tk.Frame(foot, bg=PANEL)
        row2.pack(fill="x", pady=(8, 0))
        self._button(row2, "+ Song files", self.add_song_files).pack(side="left")
        self._button(row2, "Songs folder", self.open_folder).pack(side="left", padx=8)
        row3 = tk.Frame(foot, bg=PANEL)
        row3.pack(fill="x", pady=(8, 0))
        self._button(row3, f"Theme: {THEMES[CURRENT_THEME]['name']}", self.choose_theme,
                     "chip_on").pack(side="left")
        self.side_area = ScrollArea(self.side, PANEL)
        self.side_area.pack(fill="both", expand=True, padx=(10, 4))
        self.people_frame = self.side_area.inner

    def _rebuild_people(self, data):
        """data = list of (name, songs_text)."""
        for child in self.people_frame.winfo_children():
            child.destroy()
        self.names, self.boxes, self.count_labels = [], [], []
        self.venn_pick = None
        for i, (name, songs) in enumerate(data):
            card = tk.Frame(self.people_frame, bg=CARD, padx=12, pady=10)
            card.pack(fill="x", pady=5, padx=4)
            head = tk.Frame(card, bg=CARD)
            head.pack(fill="x")
            self._avatar(head, i, 38, CARD).pack(side="left")
            mid = tk.Frame(head, bg=CARD)
            mid.pack(side="left", fill="x", expand=True, padx=10)
            var = tk.StringVar(value=name)
            tk.Entry(mid, textvariable=var, bg=HOVER, fg=TEXT, insertbackground=TEXT,
                     relief="flat", font=(self.font, 11, "bold"), highlightthickness=2,
                     highlightbackground=HOVER, highlightcolor=PERSON_COLORS[i]
                     ).pack(fill="x", ipady=2)
            count = tk.Label(mid, text="0 songs", bg=CARD, fg=MUTED, anchor="w", font=(self.font, 9))
            count.pack(fill="x", pady=(3, 0))
            if len(data) > 2:
                rm = tk.Label(head, text="✕", bg=CARD, fg=MUTED, cursor="hand2",
                              font=(self.font, 11, "bold"))
                rm.bind("<Button-1>", lambda e, idx=i: self.remove_person(idx))
                rm.bind("<Enter>", lambda e, w=rm: w.configure(fg=TEXT))
                rm.bind("<Leave>", lambda e, w=rm: w.configure(fg=MUTED))
                rm.pack(side="right")
            self._button(card, "Choose from library", lambda idx=i: self.pick_songs(idx),
                         "chip", bg=CARD).pack(anchor="w", pady=(8, 0))
            box = tk.Text(card, height=5, width=28, font=(self.font, 10), wrap="none",
                          bg=HOVER, fg=TEXT, insertbackground=TEXT, relief="flat",
                          highlightthickness=2, highlightbackground=HOVER,
                          highlightcolor=PERSON_COLORS[i], selectbackground=SELECT_BG,
                          padx=8, pady=6)
            box.pack(fill="x", pady=(8, 0))
            box.insert("1.0", songs)
            box.edit_modified(False)
            var.trace_add("write", lambda *a: self._schedule_mix())
            box.bind("<<Modified>>", lambda e, b=box: self._box_changed(b))
            self.names.append(var)
            self.boxes.append(box)
            self.count_labels.append(count)
        self.side_area.canvas.yview_moveto(0)

    # ---------- live update: every tab (and the Venn diagram) follows what you type ----------
    def _box_changed(self, box):
        if box.edit_modified():
            box.edit_modified(False)
            self._schedule_mix()

    def _schedule_mix(self):
        """Wait a moment after the last key press, then redo everything."""
        if self._mix_job is not None:
            self.root.after_cancel(self._mix_job)
        self._mix_job = self.root.after(350, self._live_mix)

    def _live_mix(self):
        self._mix_job = None
        if self.boxes:
            self.mix()

    def _collect(self):
        return [(v.get().strip() or f"Person {LETTERS[i]}", b.get("1.0", "end").strip())
                for i, (v, b) in enumerate(zip(self.names, self.boxes))]

    def add_person(self):
        data = self._collect()
        if len(data) >= MAX_PEOPLE:
            messagebox.showinfo("Limit reached", f"You can compare up to {MAX_PEOPLE} people.")
            return
        data.append((f"Person {LETTERS[len(data)]}", ""))
        self._rebuild_people(data)
        self.mix()

    def remove_person(self, idx):
        data = self._collect()
        del data[idx]
        self._rebuild_people(data)
        self.mix()

    def load_sample(self):
        scan_library()
        self.update_status()
        self._rebuild_people(auto_sample())
        self.mix()

    def clear_songs(self):
        self._rebuild_people([(n, "") for n, _ in self._collect()])
        self.mix()

    def _center(self, win, w=None, h=None):
        """Put a pop-up window in the middle of the main window."""
        win.update_idletasks()
        r = self.root
        w, h = w or win.winfo_reqwidth(), h or win.winfo_reqheight()
        x = r.winfo_rootx() + (r.winfo_width() - w) // 2
        y = r.winfo_rooty() + (r.winfo_height() - h) // 2
        win.geometry(f"+{max(x, 0)}+{max(y, 0)}")

    def update_status(self):
        n = LIB_COUNT[0]
        self.lib_label.configure(
            text=f"Songs folder: {n} song file(s) found." if n else
            "No songs found. Copy your mp3 files into the songs folder, then press Load sample.")

    # ---------- saved data (data/people.json) ----------
    def load_data(self):
        """Start with the saved people, or the sample if nothing is saved yet."""
        try:
            with open(DATA_FILE, encoding="utf-8") as f:
                raw = json.load(f)
            data = [(str(p["name"]), "\n".join(p["songs"])) for p in raw["people"]][:MAX_PEOPLE]
        except Exception:
            data = []
        saved = [x for _, t in data for x in t.splitlines() if x.strip()]
        if len(data) < 2 or (LIBRARY and not any(find_file(x) for x in saved)):
            self.load_sample()          # nothing saved, or the saved songs have no file here
        else:
            self._rebuild_people(data)
            self.mix()

    def save_data(self):
        try:
            DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
            people = [{"name": n, "songs": [x.strip() for x in t.splitlines() if x.strip()]}
                      for n, t in self._collect()]
            with open(DATA_FILE, "w", encoding="utf-8") as f:
                json.dump({"people": people}, f, indent=2, ensure_ascii=False)
        except OSError:
            pass

    def on_close(self):
        self.save_data()
        self.audio.stop()
        self.root.destroy()

    # ---------- the songs/ folder ----------
    def add_song_files(self):
        paths = filedialog.askopenfilenames(
            title="Choose song files",
            filetypes=[("Audio files", "*.wav *mp3 *.ogg *.flac"), ("All files", "*.*")])
        if not paths:
            return
        SONGS_DIR.mkdir(exist_ok=True)
        for src in paths:
            dest = SONGS_DIR / Path(src).name
            if Path(src).resolve() != dest.resolve():
                shutil.copy2(src, dest)
        scan_library()
        self.update_status()
        messagebox.showinfo(
            "Songs added",
            f"{len(paths)} file(s) copied into the songs folder.\n\n"
            "Tip: name files like  Title - Artist.mp3  so the app can show the title and artist.\n"
            "Now press 'Choose from library' on a person to add them.")

    def open_folder(self):
        SONGS_DIR.mkdir(exist_ok=True)
        try:
            if sys.platform.startswith("win"):
                os.startfile(SONGS_DIR)
            elif sys.platform == "darwin":
                subprocess.Popen(["open", str(SONGS_DIR)])
            else:
                subprocess.Popen(["xdg-open", str(SONGS_DIR)])
        except Exception:
            messagebox.showinfo("Songs folder", f"The songs are in:\n{SONGS_DIR}")

    def pick_songs(self, idx):
        """A window with every song in the songs/ folder. Tick the ones this
        person likes and press Save."""
        if self.dialog is not None:
            return
        scan_library()
        box = self.boxes[idx]
        have = parse_songs(box.get("1.0", "end"))[1]               # key -> name
        known = dict(have)                                          # songs already in this person's box
        taken = {str(find_file(sg)) for sg in known.values() if find_file(sg)}
        names = {k: v for k, v in LIB_NAMES.items() if str(LIBRARY[k]) not in taken}
        names.update(known)                                         # a file that matches a known song shows under that song
        order = sorted(names, key=lambda k: names[k].lower())

        win = tk.Toplevel(self.root)
        win.title(f"Songs for {self.names[idx].get() or 'this person'}")
        win.configure(bg=PANEL)
        win.geometry(f"{U(480)}x{U(580)}")
        self._center(win, U(480), U(580))
        win.transient(self.root)
        self.dialog = win
        self.update_status()

        tk.Label(win, text=f"Pick songs for {self.names[idx].get()}", bg=PANEL, fg=TEXT,
                 font=self.tf(14)).pack(anchor="w", padx=16, pady=(14, 0))
        tk.Label(win, text="Songs come from the songs folder. Tick = this person likes it.",
                 bg=PANEL, fg=MUTED, font=(self.font, 9)).pack(anchor="w", padx=16, pady=(2, 8))
        foot = tk.Frame(win, bg=PANEL)
        foot.pack(side="bottom", fill="x", padx=16, pady=12)
        area = ScrollArea(win, PANEL)
        area.pack(fill="both", expand=True, padx=(12, 4))
        self.dialog_area = area

        ticks = {}
        for key in order:
            var = tk.BooleanVar(value=key in have)
            ticks[key] = var
            label = names[key] + ("" if find_file(names[key]) else "     (no audio file)")
            tk.Checkbutton(area.inner, text=label, variable=var, anchor="w", bg=PANEL, fg=TEXT,
                           selectcolor=HOVER, activebackground=HOVER, activeforeground=TEXT,
                           highlightthickness=0, bd=0, font=(self.font, 10)
                           ).pack(fill="x", pady=1, padx=4)
        if not order:
            self._empty(area.inner, "The songs folder is empty. Use '+ Song files' first.")

        def close():
            self.dialog = self.dialog_area = None
            win.destroy()

        def save():
            chosen = [names[k] for k in order if ticks[k].get()]
            box.delete("1.0", "end")
            box.insert("1.0", "\n".join(chosen))
            close()
            self.mix()

        def tick_all(value):
            for v in ticks.values():
                v.set(value)

        self._button(foot, "Save", save, "accent").pack(side="right")
        self._button(foot, "Cancel", close).pack(side="right", padx=8)
        self._button(foot, "All", lambda: tick_all(True)).pack(side="left")
        self._button(foot, "None", lambda: tick_all(False)).pack(side="left", padx=8)
        win.protocol("WM_DELETE_WINDOW", close)

    # ---------- main panel: playlist header, actions, tabs, song list ----------
    def _build_main(self):
        self.main = tk.Frame(self.root, bg=PANEL)
        self.main.grid(row=0, column=1, sticky="nsew", padx=(4, 8), pady=(8, 4))
        self.hdr = tk.Canvas(self.main, height=U(230), highlightthickness=0, bg=PANEL)
        self.hdr.pack(fill="x")
        self.hdr.bind("<Configure>", self._paint_header)

        acts = tk.Frame(self.main, bg=PANEL)
        acts.pack(fill="x", padx=28, pady=(6, 0))
        self.big_play = tk.Label(acts, bg=PANEL, bd=0, cursor="hand2")
        self.big_play.pack(side="left", padx=(0, 16))
        self.big_play.bind("<Button-1>", lambda e: self.toggle())
        self._button(acts, "Mix playlists", self.mix, "white").pack(side="left")
        self._button(acts, "Save as .txt", self.save_playlist).pack(side="left", padx=8)
        self.length_var = tk.IntVar(value=12)
        self.length_var.trace_add("write", lambda *a: self._schedule_mix())
        tk.Spinbox(acts, from_=3, to=MAX_PLAYLIST, width=4, textvariable=self.length_var,
                   bg=HOVER, fg=TEXT, insertbackground=TEXT, buttonbackground=ARROW_BG,
                   relief="flat", font=(self.font, 10), highlightthickness=0
                   ).pack(side="right")
        tk.Label(acts, text="Playlist length", bg=PANEL, fg=MUTED,
                 font=(self.font, 10)).pack(side="right", padx=8)

        chips = tk.Frame(self.main, bg=PANEL)
        chips.pack(fill="x", padx=28, pady=(16, 8))
        self.tab_btns, self.areas = {}, {}
        panel = tk.Frame(self.main, bg=PANEL)
        for key, title in TABS:
            btn = self._button(chips, title, lambda k=key: self._select(k), "chip")
            btn.pack(side="left", padx=(0, 8))
            self.tab_btns[key] = btn
            self.areas[key] = ScrollArea(panel, PANEL)
        panel.pack(fill="both", expand=True, padx=(20, 8), pady=(0, 8))
        self.current = "compromise"
        self._select("compromise")

    def _select(self, key):
        self.current = key
        for k, btn in self.tab_btns.items():
            self.areas[k].pack_forget()
            on = f"tab{list(self.tab_btns).index(k)}" if TAB_COLORS else "chip_on"
            btn.set_kind(on if k == key else "chip")
        self.areas[key].pack(fill="both", expand=True)
        if key == "venn" and getattr(self, "venn_dirty", False):
            self._build_venn()               # drawn on first visit, so start-up stays quick

    def _paint_header(self, event=None):
        c, h = self.hdr, U(230)
        w = max(c.winfo_width(), 1)
        c.delete("all")
        done = False
        if HEAD_STOPS:                                        # several colours side by side, fading down
            try:
                n, step = len(HEAD_STOPS) - 1, 6
                for x in range(0, w, step):
                    f = min(x / max(w - 1, 1), 1.0) * n
                    i = min(int(f), n - 1)
                    c.create_rectangle(x, 0, x + step, h, fill=blend(HEAD_STOPS[i], HEAD_STOPS[i + 1], f - i), outline="")
                self._hdr_fade = header_fade_img(h).zoom(w // 2 + 1, 1)
                c.create_image(0, 0, image=self._hdr_fade, anchor="nw")
                done = True
            except Exception:
                c.delete("all")
        if not done:
            for y in range(0, h, 2):                          # colour fading into the panel
                c.create_rectangle(0, y, w, y + 2, fill=blend(HEAD_TOP, PANEL, (y / h) ** 0.8), outline="")
        size = U(170)
        c.create_image(U(28), U(30), image=cover_img(size), anchor="nw")
        x = U(28) + size + U(28)
        c.create_text(x + 2, U(54), text="PLAYLIST MIXER", anchor="w", fill=MUTED, font=(self.font, 10, "bold"))
        c.create_text(x, U(102), text="TUNION", anchor="w", fill=TEXT, font=self.brand_f(U(40)))
        c.create_text(x + 2, U(152), text="The union of everyone's music taste.", anchor="w", fill=FORMULA,
                      font=self.tag_f(U(12)), width=max(w - x - 20, 200))
        c.create_text(x + 2, U(184), text=self.sub_text, anchor="w", fill=SUB_TEXT,
                      font=(self.font, 10), width=max(w - x - 20, 200))

    # ---------- bottom player bar ----------
    def _build_player(self):
        bar = tk.Frame(self.root, bg=BG, height=U(92))
        bar.grid(row=1, column=0, columnspan=2, sticky="ew")
        bar.pack_propagate(False)
        left = tk.Frame(bar, bg=BG, width=U(340))
        left.pack(side="left", fill="y", padx=(14, 0))
        left.pack_propagate(False)
        self.np_icon = tk.Label(left, bg=BG, bd=0)
        self.np_icon.pack(side="left")
        txt = tk.Frame(left, bg=BG)
        txt.pack(side="left", padx=12)
        self.np_title = tk.Label(txt, text="Nothing playing", bg=BG, fg=TEXT, anchor="w", font=self.tf(11))
        self.np_title.pack(anchor="w")
        self.np_artist = tk.Label(txt, text="Click a song to play it", bg=BG, fg=MUTED,
                                  anchor="w", font=(self.font, 9))
        self.np_artist.pack(anchor="w")
        tk.Frame(bar, bg=BG, width=U(340)).pack(side="right")
        mid = tk.Frame(bar, bg=BG)
        mid.pack(side="left", fill="both", expand=True)
        self.ctrl = tk.Label(mid, bg=BG, bd=0, cursor="hand2")
        self.ctrl.pack(pady=(U(8), 0))
        self.ctrl.bind("<Button-1>", self._ctrl_click)
        row = tk.Frame(mid, bg=BG)
        row.pack()
        self.t_now = tk.Label(row, text="0:00", width=5, bg=BG, fg=MUTED, font=(self.font, 9))
        self.t_now.pack(side="left")
        self.prog = tk.Label(row, bg=BG, bd=0, cursor="hand2")
        self.prog.pack(side="left", padx=6)
        self.dragging, self.drag_sec = False, 0
        self.prog.bind("<Button-1>", self._prog_press)           # click or drag the song line
        self.prog.bind("<B1-Motion>", self._prog_drag)
        self.prog.bind("<ButtonRelease-1>", self._prog_release)
        self.t_end = tk.Label(row, text="0:00", width=5, bg=BG, fg=MUTED, font=(self.font, 9))
        self.t_end.pack(side="left")
        self._update_player()

    def _ctrl_click(self, e):
        third = U(220) / 3
        if e.x < third:
            self._step(-1)
        elif e.x < 2 * third:
            self.toggle()
        else:
            self._step(1)

    def _draw_progress(self):
        w, h = U(480), U(8)
        dur = song_length(self.now) if self.now else 0
        pos = self.drag_sec if self.dragging else self.elapsed
        filled = int(w * pos / dur) // 3 * 3 if dur and pos > 0 else 0   # steps of 3px keep dragging smooth
        self.prog.configure(image=seek_bar_img(w, U(18), h, filled, ACCENT, bool(self.now)))
        self.t_now.configure(text=clock(pos))
        self.t_end.configure(text=clock(dur))

    def _update_player(self):
        if self.now:
            title, artist = split_song(self.now)
            self.np_icon.configure(image=song_img(self.now, U(56)))
            self.np_title.configure(text=title)
            hint = ("" if self.audible else
                    "  ·  no audio file" if find_file(self.now) is None else
                    "  ·  can't play this file (mp3/wav work; for ogg/flac: pip install pygame)")
            self.np_artist.configure(text=(artist or "Tunion") + hint)
        else:
            self.np_icon.configure(image=blank_img(U(56)))
            self.np_title.configure(text="Nothing playing")
            self.np_artist.configure(text="Click a song to play it")
        self.ctrl.configure(image=controls_img(self.playing, U(220), U(46)))
        self.big_play.configure(image=big_play_img(self.playing, U(60)))
        self._draw_progress()
        for lbl, name in self.title_labels:
            try:
                lbl.configure(fg=ACCENT if name == self.now else TEXT)
            except tk.TclError:
                pass

    def _play(self, name):
        self.now, self.elapsed, self.playing = name, 0, True
        path = find_file(name)
        if path is None:                                   # maybe a file was added after start-up
            scan_library()
            path = find_file(name)
        self.audible = bool(path) and self.audio.play(path)
        if not path:
            self.audio.stop()
        self._update_player()

    def toggle(self):
        if not self.now:
            if self.last_playlist:
                self._play(self.last_playlist[0])
            return
        self.playing = not self.playing
        if self.audible:
            if self.playing:
                if not self.audio.resume(find_file(self.now)):
                    self.elapsed = 0                      # winsound cannot resume: starts again
            else:
                self.audio.pause()
        self._update_player()

    def _prog_pos(self, x):
        """Mouse x on the song line -> seconds into the song."""
        return song_length(self.now) * max(0.0, min(x / U(480), 1.0))

    def _prog_press(self, e):
        if self.now:
            self.dragging, self.drag_sec = True, self._prog_pos(e.x)
            self._draw_progress()

    def _prog_drag(self, e):
        if self.dragging:
            self.drag_sec = self._prog_pos(e.x)
            self._draw_progress()

    def _prog_release(self, e):
        if self.dragging:
            self.drag_sec = self._prog_pos(e.x)
            self.dragging = False
            self.seek_to(self.drag_sec)

    def seek_to(self, sec):
        dur = song_length(self.now)
        if sec >= dur - 1:                                   # past the end: next song
            self._step(1)
            return
        sec = max(0, sec)
        if self.audible and not self.audio.seek(find_file(self.now), sec, self.playing):
            self._draw_progress()                            # this sound mode cannot jump: snap back
            return
        self.elapsed = int(sec)
        self._draw_progress()

    def _step(self, d):
        pl = self.last_playlist
        if not pl:
            return
        if d < 0 and self.elapsed > 3:                        # like most players: restart first
            self.elapsed = 0
            if self.audible:
                self.playing = True
                self.audio.play(find_file(self.now))
                self._update_player()
            self._draw_progress()
            return
        i = pl.index(self.now) if self.now in pl else -1
        self._play(pl[(i + d) % len(pl)])

    def _tick(self):
        if self.playing and self.now:
            self.elapsed += 1
            if self.elapsed >= song_length(self.now):
                self._step(1)
            else:
                self._draw_progress()
        self._tick_job = self.root.after(1000, self._tick)

    # ---------- theme ----------
    def choose_theme(self):
        """A small window that shows every theme with its colours."""
        if self.dialog is not None:
            return
        win = tk.Toplevel(self.root)
        win.title("Choose a theme")
        win.configure(bg=PANEL)
        win.transient(self.root)
        win.resizable(False, False)
        self.dialog = win

        def close():
            self.dialog = None
            win.destroy()

        def pick(name):
            close()
            if name != CURRENT_THEME:
                self.set_theme(name)

        tk.Label(win, text="Choose a theme", bg=PANEL, fg=TEXT, font=self.tf(14)
                 ).pack(anchor="w", padx=18, pady=(16, 6))
        for key in THEME_ORDER:
            t = THEMES[key]
            now = key == CURRENT_THEME
            row = tk.Frame(win, bg=HOVER if now else CARD, padx=12, pady=10)
            row.pack(fill="x", padx=14, pady=4)
            dots = tk.Canvas(row, width=U(96), height=U(30), bg=row["bg"], highlightthickness=0)
            dots.pack(side="left")
            for k, c in enumerate((t["HEAD_TOP"], t["ACCENT"], t["CHIP_ON"], t["PERSON_COLORS"][2])):
                dots.create_oval(U(2 + k * 22), U(3), U(26 + k * 22), U(27), fill=c,
                                 outline=row["bg"], width=2)
            tk.Label(row, text=t["name"], bg=row["bg"], fg=TEXT, width=16, anchor="w",
                     font=(self.font, 11, "bold")).pack(side="left", padx=(8, 8))
            if now:
                tk.Label(row, text="●  In use", bg=row["bg"], fg=ACCENT,
                         font=(self.font, 10, "bold")).pack(side="right")
            else:
                self._button(row, "Use", lambda k=key: pick(k), "accent", bg=row["bg"]).pack(side="right")
        self._button(win, "Close", close, "ghost").pack(pady=(8, 16))
        win.protocol("WM_DELETE_WINDOW", close)
        self._center(win)

    def next_theme(self):
        """Switch to the next theme in the list."""
        self.set_theme(THEME_ORDER[(THEME_ORDER.index(CURRENT_THEME) + 1) % len(THEME_ORDER)])

    def set_theme(self, name):
        """Switch to a theme: save the work, redraw every window part."""
        self.save_data()
        for job in (self._tick_job, self._mix_job):
            if job is not None:
                self.root.after_cancel(job)
        self.audio.stop()
        root = self.root
        for w in root.winfo_children():
            w.destroy()
        apply_theme(name)
        save_theme_name(name)
        PlaylistMixerApp(root, keep_window=True)

    # ---------- output helpers ----------
    def _reset(self, key):
        inner = self.areas[key].inner
        for w in inner.winfo_children():
            w.destroy()
        pad = tk.Frame(inner, bg=PANEL, padx=4)
        pad.pack(fill="x")
        return pad

    def _head(self, parent, title, formula=None, person=None):
        top = tk.Frame(parent, bg=PANEL)
        top.pack(fill="x", pady=(16, 0))
        if person is not None:
            self._avatar(top, person, 28).pack(side="left", padx=(0, 10))
        tk.Label(top, text=title, bg=PANEL, fg=TEXT, font=self.tf(17)).pack(side="left")
        if formula:
            tk.Label(parent, text=formula, bg=PANEL, fg=FORMULA, anchor="w", justify="left",
                     wraplength=760, font=(self.font, 10, "italic")).pack(fill="x", pady=(2, 6))

    def _note(self, parent, text):
        tk.Label(parent, text=text, bg=PANEL, fg=MUTED, anchor="w", justify="left",
                 wraplength=760, font=(self.font, 10)).pack(fill="x", pady=(12, 0))

    def _empty(self, parent, text):
        tk.Label(parent, text=text, bg=PANEL, fg=MUTED, pady=24, wraplength=700,
                 font=(self.font, 11)).pack(fill="x")

    def _table_head(self, parent, numbered=False, chips=True):
        row = tk.Frame(parent, bg=PANEL)
        row.pack(fill="x", pady=(2, 0))
        if numbered:
            tk.Label(row, text="#", width=3, bg=PANEL, fg=MUTED, font=(self.font, 9, "bold")
                     ).pack(side="left", padx=(11, 0))
        tk.Label(row, text="TITLE", bg=PANEL, fg=MUTED, font=(self.font, 9, "bold")
                 ).pack(side="left", padx=(11 if not numbered else 62 + U(8), 0))
        if chips:
            tk.Label(row, text="SHARED BY", bg=PANEL, fg=MUTED, font=(self.font, 9, "bold")
                     ).pack(side="right", padx=12)
        tk.Frame(parent, bg=LINE, height=1).pack(fill="x", pady=(6, 4))

    def _song_row(self, parent, key, res, people, index=None, chips=True):
        name = res["display"][key]
        title, artist = split_song(name)
        row = tk.Frame(parent, bg=PANEL, cursor="hand2")
        row.pack(fill="x", pady=1)
        edge = tk.Frame(row, bg=PANEL, width=3)                # rose edge appears on hover
        edge.pack(side="left", fill="y")
        if index is not None:
            tk.Label(row, text=str(index), width=3, bg=PANEL, fg=MUTED,
                     font=(self.font, 11)).pack(side="left", padx=(8, 0))
        tk.Label(row, image=song_img(name, U(46)), bg=PANEL, bd=0).pack(side="left", padx=8, pady=6)
        txt = tk.Frame(row, bg=PANEL)
        txt.pack(side="left", fill="x", expand=True)
        lbl = tk.Label(txt, text=title, bg=PANEL, fg=ACCENT if name == self.now else TEXT,
                       anchor="w", font=self.tf(12))
        lbl.pack(fill="x")
        self.title_labels.append((lbl, name))
        if artist:
            tk.Label(txt, text=artist, bg=PANEL, fg=MUTED, anchor="w",
                     font=(self.font, 10)).pack(fill="x")
        if chips:
            box = tk.Frame(row, bg=PANEL)
            box.pack(side="right", padx=12)
            for i, s in enumerate(res["sets"]):
                if key in s:
                    self._avatar(box, i, 26).pack(side="left", padx=2)
        everything = [row] + descendants(row)                  # hover highlight + click to play

        def paint(color):
            for w in everything:
                try:
                    if w is edge:
                        w.configure(bg=ACCENT if color == HOVER else PANEL)
                    else:
                        w.configure(bg=color)
                except tk.TclError:
                    pass

        def leave(e):
            under = row.winfo_containing(e.x_root, e.y_root)
            if under is None or not str(under).startswith(str(row)):
                paint(PANEL)
        for w in everything:
            w.bind("<Enter>", lambda e: paint(HOVER), add="+")
            w.bind("<Leave>", leave, add="+")
            w.bind("<Button-1>", lambda e, n=name: self._play(n), add="+")

    # ---------- main action ----------
    def mix(self):
        people = self._collect()
        res = analyse([p[1] for p in people])
        self.last_result, self.last_people = res, people
        self.title_labels = []
        n, disp = res["n"], res["display"]
        letters = LETTERS[:n]
        inter_all = " ∩ ".join(letters)
        union_all = " ∪ ".join(letters)
        by_name = lambda k: disp[k].lower()

        for i, s in enumerate(res["sets"]):
            self.count_labels[i].configure(text=f"{len(s)} song{'s' if len(s) != 1 else ''}")
        sizes = "   ".join(f"|{LETTERS[i]}| = {len(s)} ({people[i][0]})" for i, s in enumerate(res["sets"]))
        ignored = sum(res["repeats"])

        # tab: compromise playlist
        try:
            typed = int(self.length_var.get())
            length = max(1, min(typed, MAX_PLAYLIST))
            if typed != length:
                self.length_var.set(length)                # typed over the limit: pull it back
        except (tk.TclError, ValueError):
            length = 12
        playlist = compromise(res, length)
        self.last_playlist = [disp[k] for k in playlist]
        tally = [sum(1 for k in playlist if k in s) for s in res["sets"]]
        sims = [jaccard(res["sets"][i], res["sets"][j]) for i, j in combinations(range(n), 2)]
        avg = round(sum(sims) / len(sims) * 100) if sims else 0
        who = ", ".join(p[0] for p in people[:-1]) + (" and " if n > 1 else "") + people[-1][0]
        self.sub_text = (f"Made for {who}. {len(playlist)} songs, {len(res['all'])} distinct, "
                         f"{len(res['everyone'])} loved by everyone, {avg}% average match.")
        self._paint_header()

        p = self._reset("compromise")
        self._head(p, "Your mix", "Shared songs first, then unique songs one person at a time.")
        self._table_head(p, numbered=True)
        for pos, k in enumerate(playlist, 1):
            self._song_row(p, k, res, people, index=pos)
        if not playlist:
            self._empty(p, "Add some songs first, then press Mix playlists.")
        self._head(p, "Whose taste made the cut")
        for i in range(n):
            card = tk.Frame(p, bg=CARD)
            card.pack(fill="x", pady=3)
            self._avatar(card, i, 30, CARD).pack(side="left", padx=(12, 10), pady=9)
            tk.Label(card, text=people[i][0], width=14, anchor="w", bg=CARD, fg=TEXT,
                     font=(self.font, 11, "bold")).pack(side="left")
            self._bar(card, tally[i] / max(len(playlist), 1), PERSON_COLORS[i]).pack(side="left", padx=8)
            tk.Label(card, text=f"{tally[i]} songs", bg=CARD, fg=MUTED,
                     font=(self.font, 10)).pack(side="left")

        # tab: shared by everyone
        p = self._reset("everyone")
        self._head(p, "Songs everyone loves", f"{inter_all}   →   |{inter_all}| = {len(res['everyone'])}")
        self._table_head(p)
        for k in sorted(res["everyone"], key=by_name):
            self._song_row(p, k, res, people)
        if not res["everyone"]:
            self._empty(p, "No song is in every list yet.")
        self._note(p, sizes + (f"\n{ignored} repeated line(s) ignored, because a set has no repeats."
                               if ignored else ""))

        # tab: shared by 2+
        p = self._reset("shared2")
        pair_formula = " ∪ ".join(f"({LETTERS[i]} ∩ {LETTERS[j]})" for i, j in combinations(range(n), 2))
        ranked = sorted(res["shared2"], key=lambda k: (-res["count"][k], by_name(k)))
        self._head(p, f"{len(ranked)} of {len(res['all'])} songs are shared",
                   f"Songs in at least two sets:  {pair_formula}")
        self._table_head(p)
        for k in ranked:
            self._song_row(p, k, res, people)
        if not ranked:
            self._empty(p, "No song is shared yet.")

        # tab: unique songs
        p = self._reset("unique")
        self._head(p, "All distinct songs", f"{union_all}   →   |{union_all}| = {len(res['all'])}")
        for i in range(n):
            others = " ∪ ".join(l for j, l in enumerate(letters) if j != i)
            songs = sorted(res["unique"][i], key=by_name)
            self._head(p, f"Only {people[i][0]}",
                       f"{letters[i]} − ({others})   →   {len(songs)} song(s)", person=i)
            for k in songs:
                self._song_row(p, k, res, people, chips=False)
            if not songs:
                self._empty(p, "Nothing unique.")

        # tab: Venn diagram (built when you open it)
        self.venn_dirty = True
        if self.current == "venn":
            self._build_venn()

        # tab: similarity
        p = self._reset("similarity")
        self._head(p, "How alike are your tastes?",
                   "Jaccard index = |A ∩ B| / |A ∪ B|    where |A ∪ B| = |A| + |B| − |A ∩ B|")
        for i, j in combinations(range(n), 2):
            a, b = res["sets"][i], res["sets"][j]
            pct = jaccard(a, b) * 100
            card = tk.Frame(p, bg=CARD, padx=16, pady=12)
            card.pack(fill="x", pady=4)
            top = tk.Frame(card, bg=CARD)
            top.pack(fill="x")
            self._avatar(top, i, 32, CARD).pack(side="left")
            self._avatar(top, j, 32, CARD).pack(side="left", padx=(4, 12))
            txt = tk.Frame(top, bg=CARD)
            txt.pack(side="left")
            tk.Label(txt, text=f"{people[i][0]} and {people[j][0]}", bg=CARD, fg=TEXT,
                     font=(self.font, 12, "bold")).pack(anchor="w")
            tk.Label(txt, text=f"|∩| = {len(a & b)},   |∪| = {len(a | b)}", bg=CARD, fg=MUTED,
                     font=(self.font, 10)).pack(anchor="w")
            tk.Label(top, text=f"{pct:.0f}%", bg=CARD, fg=ACCENT, font=self.tf(24)).pack(side="right")
            self._bar(card, pct / 100, ACCENT, w=620, h=10).pack(anchor="w", pady=(10, 0))
        if n < 2:
            self._empty(p, "Add a second person to compare tastes.")
        self.save_data()

    # ---------- Venn diagram tab ----------
    def _venn_default(self):
        return list(range(self.last_result["n"]))              # everyone gets a shape

    def _toggle_venn(self, i):
        """Tick / untick a person in the Venn diagram (at least 2 stay)."""
        n = self.last_result["n"]
        pick = sorted(k for k in (self.venn_pick or []) if k < n) or self._venn_default()
        if i in pick:
            if len(pick) > 2:
                pick.remove(i)
        else:
            pick.append(i)
        self.venn_pick = sorted(pick)
        self._build_venn()

    def _region_card(self, p, avatars, title, count, formula, songs):
        card = tk.Frame(p, bg=CARD, padx=14, pady=10)
        card.pack(fill="x", pady=3)
        top = tk.Frame(card, bg=CARD)
        top.pack(fill="x")
        for i in avatars:
            self._avatar(top, i, 22, CARD).pack(side="left", padx=(0, 3))
        tk.Label(top, text=title, bg=CARD, fg=TEXT, font=(self.font, 11, "bold")
                 ).pack(side="left", padx=(6, 0))
        tk.Label(top, text=f"{count} song{'s' if count != 1 else ''}", bg=CARD,
                 fg=ACCENT, font=(self.font, 10, "bold")).pack(side="right")
        if formula:
            tk.Label(card, text=formula, bg=CARD, fg=FORMULA, anchor="w", justify="left",
                     wraplength=U(640), font=(self.font, 9, "italic")).pack(fill="x", pady=(2, 0))
        tk.Label(card, text="  •  ".join(songs) if songs else "No songs in this region.",
                 bg=CARD, fg=MUTED if songs else DIM, anchor="w", justify="left",
                 wraplength=U(640), font=(self.font, 10)).pack(fill="x", pady=(6, 0))

    def _build_venn(self):
        self.venn_dirty = False
        people, res = self.last_people, self.last_result
        n = res["n"]
        p = self._reset("venn")
        if n < 2:
            self._head(p, "Venn diagram")
            self._empty(p, "Add a second person to see the Venn diagram.")
            return
        pick = sorted(k for k in (self.venn_pick or []) if k < n)
        if len(pick) < 2:
            pick = self._venn_default()
        m = len(pick)
        sets, letters = [res["sets"][i] for i in pick], [LETTERS[i] for i in pick]
        pn = [people[i][0] for i in pick]
        groups = venn_regions(sets, limit=m)
        universe = set().union(*sets)
        self._head(p, "Venn diagram",
                   f"U = {' ∪ '.join(letters)}   →   |U| = {len(universe)} different songs")
        if n > 3:                                   # 4 to 6 people: choose who is in the diagram
            bar = tk.Frame(p, bg=PANEL)
            bar.pack(fill="x", pady=(0, 6))
            tk.Label(bar, text="In the diagram:", bg=PANEL, fg=MUTED,
                     font=(self.font, 10)).pack(side="left", padx=(0, 8))
            for i in range(n):
                self._button(bar, f"{LETTERS[i]} · {people[i][0]}", lambda i=i: self._toggle_venn(i),
                             "chip_on" if i in pick else "chip").pack(side="left", padx=(0, 6))

        big = m >= 4
        vw, vh = (VENN_BIG_W, VENN_BIG_H) if big else (VENN_W, VENN_H)
        cv = tk.Canvas(p, width=U(vw), height=U(vh), bg=CARD, highlightthickness=0)
        cv.pack(anchor="w", pady=(8, 0))
        cv.create_rectangle(U(6), U(6), U(vw - 6), U(vh - 6), outline=LINE, width=2)
        cv.create_text(U(18), U(14), anchor="nw", fill=MUTED, font=(self.font, 10, "italic"),
                       text=f"U  ·  |U| = {len(universe)}")
        if big:
            geo = venn_geometry(m)
            spots, names = geo["spots"], geo["names"]
            for k, poly in enumerate(geo["polys"]):
                cv.create_polygon([U(v) for v in poly], fill="", outline=PERSON_COLORS[pick[k]],
                                  width=max(2, U(2.4)))
            num_font = self.tf({4: 15, 5: 12, 6: 11}[m])
        else:
            r, centres, spots, names = venn_layout(m)
            cv.create_image(0, 0, image=venn_img(m, pick), anchor="nw")
            num_font = self.tf(20)
        for k in range(m):
            x, y = names[k]
            tid = cv.create_text(U(x), U(y), fill=PERSON_COLORS[pick[k]], font=(self.font, 11, "bold"),
                                 text=f"{pn[k]}  ({len(sets[k])})")
            x1, y1, x2, y2 = cv.bbox(tid)
            cv.create_rectangle(x1 - 6, y1 - 2, x2 + 6, y2 + 2, fill=CARD, outline="")
            cv.tag_raise(tid)
        for key, (x, y) in spots.items():
            num = len(groups.get(key, ()))
            cv.create_text(U(x), U(y), text=str(num), fill=TEXT if num else MUTED, font=num_font)
        if big:
            hidden = sum(len(v) for k, v in groups.items() if k not in spots)
            if hidden:
                self._note(p, f"{hidden} song(s) are in overlaps too small to write a number in "
                              "(a diagram with 6 shapes cannot show every overlap). "
                              "They are still counted in the lists below.")

        self._head(p, "What is in each region", "Counts above are |region|; the songs are listed here.")
        if big:
            order = sorted(groups, key=lambda k: (-len(k), k))      # only regions that have songs
        else:
            order = sorted(spots, key=lambda k: (len(k) if len(k) < m else 99, k))
        for key in order:
            songs = sorted((res["display"][k] for k in groups.get(key, ())), key=str.lower)
            out = [j for j in range(m) if j not in key]
            if len(key) == m:
                title = "Everyone" if m > 2 else f"{pn[key[0]]} and {pn[key[1]]}"
                formula = " ∩ ".join(letters[i] for i in key)
            elif len(key) == 1:
                others = " ∪ ".join(letters[j] for j in out)
                title, formula = f"Only {pn[key[0]]}", f"{letters[key[0]]} − ({others})"
            else:
                title = " + ".join(pn[i] for i in key) + " only"
                formula = f"({' ∩ '.join(letters[i] for i in key)}) − " + (
                    letters[out[0]] if len(out) == 1 else f"({' ∪ '.join(letters[j] for j in out)})")
            self._region_card(p, [pick[i] for i in key], title, len(songs), formula, songs)

    # ---------- extras ----------
    def save_playlist(self):
        if not self.last_playlist:
            messagebox.showinfo("Nothing to save", "Press Mix playlists first.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".txt", initialfile="compromise_playlist.txt",
                                            filetypes=[("Text file", "*.txt")])
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write("Compromise playlist\n\n")
                for i, song in enumerate(self.last_playlist, 1):
                    f.write(f"{i}. {song}\n")
            messagebox.showinfo("Saved", f"Playlist saved to:\n{path}")


def main():
    root = tk.Tk()
    PlaylistMixerApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
