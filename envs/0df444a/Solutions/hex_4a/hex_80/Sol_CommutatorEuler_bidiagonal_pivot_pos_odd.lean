-- Prove2me | solution 1 for CommutatorEuler.bidiagonal_pivot_pos_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:14:24.307989+00:00
-- url     : https://prove2.me/submissions/d77b1ebe-0330-4c69-a698-dc79f17d54bd

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j r : Nat) (h : 2 * j + 1 ≤ d) :
    r + 1 ≤ d - (2 * j + 1) + r + 1 ∧ 2 * j + 1 ≤ d := by
  constructor
  · omega
  · exact h
