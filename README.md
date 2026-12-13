# BSCS-Discrete-Structures-Playlist-Mixer
 Tunion (tune + union): a Python music playlist mixer that uses set theory, Venn diagrams and Jaccard similarity to find shared tastes and build a fair group playlist. Discrete Structures project.
 # 🎵 Tunion: tune + union

A desktop playlist mixer built as my 2nd semester **Discrete Structures** project.
Each person's music taste is treated as a **set** of songs, and set operations
show what the group shares and what makes each person unique.

## Features
- Compare the music taste of up to 6 people
- Build a fair "compromise playlist": shared songs first, then unique songs
  added one person at a time
- See songs shared by everyone, shared by 2 or more, or unique to one person
- Venn diagrams, with region-by-region song lists
- Similarity score for every pair of people
- Built-in music player, 7 colour themes and playlist export to .txt
- Changes update live and are saved automatically

## Discrete Structures concepts
| Concept | Use in Tunion |
|---|---|
| Set | A person's songs, with no duplicates |
| Union (A ∪ B) | All different songs |
| Intersection (A ∩ B) | Songs both people like |
| Difference (A − B) | Songs only A likes |
| Cardinality (\|A\|) | Number of songs |
| Jaccard index | \|A ∩ B\| / \|A ∪ B\|, the similarity of two tastes |
| Venn diagram | Shows which songs belong to which sets |

## Built with
Python 3 and Tkinter

## How to run
    python tunion.py

Add your own audio files to the `songs/` folder, ideally named `Title - Artist.mp3`.
On Windows, mp3 and wav play without extra installs.
For ogg and flac support: `pip install pygame`
