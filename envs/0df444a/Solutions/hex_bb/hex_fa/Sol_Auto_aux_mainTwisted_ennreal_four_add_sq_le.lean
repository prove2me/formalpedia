-- Prove2me | solution 1 for Auto.aux_mainTwisted_ennreal_four_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:50.495271+00:00
-- url     : https://prove2.me/submissions/a6240add-e894-4414-a5f5-1efae53ec1e3

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(a b c d : ℝ≥0∞) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  rcases eq_or_ne d ⊤ with rfl | hd
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  lift d to ℝ≥0 using hd
  have : ((a : ℝ) + b + c + d) ^ 2 ≤ 4 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((a : ℝ) - c), sq_nonneg ((a : ℝ) - d),
      sq_nonneg ((b : ℝ) - c), sq_nonneg ((b : ℝ) - d), sq_nonneg ((c : ℝ) - d)]
  have h2 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by exact_mod_cast this
  exact_mod_cast h2
