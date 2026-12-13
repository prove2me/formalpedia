-- Prove2me | solution 2 for Airr_9Q3TDC.thm5_deg3_split_and_hook_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:24.451516+00:00
-- url     : https://prove2.me/submissions/b5df4154-29f2-4058-8600-4db9cd9d281c

import Mathlib
theorem solution :
    5 + 10 = 15 ∧ 3 * 4 < 14 ∧ 3 * 5 = 15 ∧ 2 * 6 < 14 := by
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
