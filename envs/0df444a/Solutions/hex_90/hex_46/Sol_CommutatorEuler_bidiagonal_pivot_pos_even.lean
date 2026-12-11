-- Prove2me | solution 1 for CommutatorEuler.bidiagonal_pivot_pos_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:14:13.042402+00:00
-- url     : https://prove2.me/submissions/5aa3f096-e700-4045-a8b6-1a3b37cf9635

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j r : Nat) (h : 2 * j ≤ d) :
    r + 1 ≤ d - 2 * j + r + 1 ∧ 2 * j ≤ d := by
  constructor
  · omega
  · exact h
