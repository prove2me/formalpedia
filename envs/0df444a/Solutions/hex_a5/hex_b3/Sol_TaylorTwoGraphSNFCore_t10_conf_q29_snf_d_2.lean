-- Prove2me | solution 2 for TaylorTwoGraphSNFCore.t10_conf_q29_snf_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:37.041333+00:00
-- url     : https://prove2.me/submissions/8ff2a726-b494-4204-9ca8-6df3c5b2423d

import Mathlib
theorem solution : 16 + 14 + 1 + 29 = 60 ∧ (29 - 9) / 4 = 5 ∧ 6 * ((29 - 9) / 4) = 30 := by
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
