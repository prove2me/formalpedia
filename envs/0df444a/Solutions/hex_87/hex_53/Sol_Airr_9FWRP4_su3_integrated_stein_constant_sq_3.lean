-- Prove2me | solution 3 for Airr_9FWRP4.su3_integrated_stein_constant_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:30.393075+00:00
-- url     : https://prove2.me/submissions/82e37a07-b8f3-4280-9dc5-b256d9385d97

import Mathlib
theorem solution :
    (8 * 8 * 2 * 8 * 9 = 3 * 8 * 8 * 48) ∧ (4 * 4 * 3 = 48) := by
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
