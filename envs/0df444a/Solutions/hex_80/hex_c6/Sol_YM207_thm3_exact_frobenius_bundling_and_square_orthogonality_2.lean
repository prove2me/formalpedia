-- Prove2me | solution 2 for YM207.thm3_exact_frobenius_bundling_and_square_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:29.582283+00:00
-- url     : https://prove2.me/submissions/15f6225a-02a5-4fb5-bc08-4376d65e1097

import Mathlib
theorem solution :
    (25 - 21 = 4) ∧ (4 * 100 = 16 * 25) ∧
    (17 - 13 = 4) ∧ (4 * 10000 = 2352 * 17 + 16) ∧
    (99 = 4 * 24 + 3) ∧ (99 - 99 = 0) ∧ (67 - 67 = 0) := by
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
