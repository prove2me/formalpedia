-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.ladder_2row_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:22:07.011287+00:00
-- url     : https://prove2.me/submissions/bdd24edc-0b86-48a5-b64b-259c40950789

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx : Nat) :
    numLinks Lx 2 = 5 * Lx + 2 ∧
    numVerts Lx 2 = 3 * Lx + 3 ∧
    numPlaquettes Lx 2 = 2 * Lx := by
  unfold numLinks numLinksH numLinksV numVerts numPlaquettes
  omega
