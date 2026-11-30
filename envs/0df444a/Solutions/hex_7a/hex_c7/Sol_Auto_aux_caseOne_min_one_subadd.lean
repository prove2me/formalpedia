-- Prove2me | solution 1 for Auto.aux_caseOne_min_one_subadd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T14:41:33.521442+00:00
-- url     : https://prove2.me/submissions/bdf66338-1a65-4a76-aa8e-9935490e77d1

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  have h : min 1 (a + b) ≤ (1 : ℝ) := min_le_left _ _
  by_cases ha : 1 ≤ a
  · rw [min_eq_left ha]
    exact h.trans (le_add_of_nonneg_right (le_min zero_le_one hb0))
  by_cases hb : 1 ≤ b
  · rw [min_eq_left hb]
    exact h.trans (le_add_of_nonneg_left (le_min zero_le_one ha0))
  rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)]
  exact min_le_right _ _
