-- Prove2me | solution 1 for SpecialFunctionMonotonicity.digamma_pade_sandwich_width_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:08:24.831209+00:00
-- url     : https://prove2.me/submissions/a4687a2c-9668-442f-9412-33a87e6d3524

import Mathlib.Tactic

theorem solution (uNum uDen : Int) (hu : 0 < uNum) (hd : 0 < uDen) :
    let A := 24 * uNum ^ 2
    uDen ^ 2 * (5 * A + 21 * uDen ^ 2) - 5 * uDen ^ 2 * A = 21 * uDen ^ 4 ∧
    0 < A * (5 * A + 21 * uDen ^ 2) ∧
    0 < 21 * uDen ^ 4 ∧
    (5 * 6 < 1 * 51 ∧ 51 - 30 = 21) := by
  intro A
  refine ⟨by simp only [A]; ring, ?_, by positivity, by norm_num⟩
  have : 0 < A := by simp only [A]; positivity
  positivity
