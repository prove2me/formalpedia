-- Prove2me | solution 2 for QuantumCloningEstimation.univ_cloning_beats_estimation_strict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:42.861093+00:00
-- url     : https://prove2.me/submissions/d00f7d80-203a-4b3c-a307-083c35816b69

import Mathlib
theorem solution (d M : Int) (hd : 2 ≤ d) :
    (d + 2 * M - 1) - 2 * M = d - 1 ∧ 0 < d - 1 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
