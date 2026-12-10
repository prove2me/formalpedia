-- Prove2me | solution 1 for Ilic2026.lemma21_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:20:14.592338+00:00
-- url     : https://prove2.me/submissions/b52f20b8-abf1-4b7b-8421-74adb243ec57

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib
open Ilic2026

open SimpleGraph

theorem solution (x y l : ℝ) (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    1 / max x y ≤ 2 / (x + y) ∧ 1 / x + 1 / y - 1 / l ≤ 1 / max x y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  constructor
  · rw [div_le_div_iff₀ (lt_max_of_lt_left hx0) (by linarith)]
    have := le_max_left x y
    have := le_max_right x y
    linarith
  · rcases le_total x y with h | h
    · rw [max_eq_right h]
      have : 1 / x ≤ 1 / l := one_div_le_one_div_of_le hl hx
      linarith
    · rw [max_eq_left h]
      have : 1 / y ≤ 1 / l := one_div_le_one_div_of_le hl hy
      linarith


