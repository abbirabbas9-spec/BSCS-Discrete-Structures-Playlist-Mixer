import tkinter as tk
from tkinter import font as tkfont

root = tk.Tk()
root.withdraw()

title_candidates = [
    "Bahnschrift SemiBold", "Bahnschrift", "Franklin Gothic Heavy",
    "Tw Cen MT", "Century Gothic", "Segoe UI Black", "Arial Black"
]

script_candidates = [
    "Segoe Script", "Brush Script MT", "Freestyle Script", "Lucida Handwriting",
    "Century Gothic", "Segoe UI Variable Display", "Segoe UI"
]

def pick(cands):
    av = set(tkfont.families())
    for c in cands:
        if c in av:
            return c
    return "Helvetica"

chosen_title = pick(title_candidates)
chosen_tagline = pick(script_candidates)

print("Chosen Title Font:", chosen_title)
print("Chosen Tagline Font:", chosen_tagline)

root.destroy()
