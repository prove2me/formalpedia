-- Prove2me | solution 1 for Kyprianou.Ch05.creepingRationalIntermediateV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:54:57.307522+00:00
-- url     : https://prove2.me/submissions/0f5180f4-0e0c-4365-ac5d-e63d0f99c278

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- Choose a rational between max 0 a and x. -/
theorem solution (a x : ℝ) (hx : 0 < x) (hax : a < x) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ a < (r : ℝ) ∧ (r : ℝ) < x := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (max_lt hx hax)
  exact ⟨r, lt_of_le_of_lt (le_max_left 0 a) hr₁,
    lt_of_le_of_lt (le_max_right 0 a) hr₁, hr₂⟩

