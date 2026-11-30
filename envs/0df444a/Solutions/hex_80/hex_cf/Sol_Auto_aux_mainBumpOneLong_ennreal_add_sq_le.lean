-- Prove2me | solution 1 for Auto.aux_mainBumpOneLong_ennreal_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:51.885473+00:00
-- url     : https://prove2.me/submissions/a0468dd2-91b2-41d7-9d63-1c1013589abd

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(u v : ℝ≥0∞) :
    (u + v) ^ (2 : ℝ) ≤ 2 * (u ^ (2 : ℝ) + v ^ (2 : ℝ)) := by
  simp only [ENNReal.rpow_two]
  rcases eq_or_ne u ⊤ with rfl | hu
  · simp
  rcases eq_or_ne v ⊤ with rfl | hv
  · simp
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  have : ((u : ℝ) + v) ^ 2 ≤ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by nlinarith [sq_nonneg ((u : ℝ) - v)]
  have h2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by exact_mod_cast this
  exact_mod_cast h2
