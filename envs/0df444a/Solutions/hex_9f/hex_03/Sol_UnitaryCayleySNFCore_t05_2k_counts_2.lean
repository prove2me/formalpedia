-- Prove2me | solution 2 for UnitaryCayleySNFCore.t05_2k_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.479714+00:00
-- url     : https://prove2.me/submissions/00d63c06-5df9-41e6-9c66-17f46f12f698

import Mathlib
theorem solution :
    2 + 1 + 1 = 4 ∧
    2 + 4 + 1 + 1 = 8 ∧ 2 * 10 = 20 ∧
    2 + 12 + 1 + 1 = 16 ∧ 6 * 22 = 132 ∧
    2 + 28 + 1 + 1 = 32 ∧ 14 * 46 = 644 := by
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
