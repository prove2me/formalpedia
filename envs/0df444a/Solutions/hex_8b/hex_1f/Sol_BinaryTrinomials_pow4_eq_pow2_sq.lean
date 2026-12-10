-- Prove2me | solution 1 for BinaryTrinomials.pow4_eq_pow2_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:44:57.362604+00:00
-- url     : https://prove2.me/submissions/35e8bd12-f219-4154-88ea-501faa0afcd4

import Mathlib.Tactic.Ring
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (k : Nat) : pow4 k = npow 2 k * npow 2 k := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [pow4, npow]; rw [ih]; ring
