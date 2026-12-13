-- Prove2me | solution 2 for FarkasCasimirK4TwoLoopCerts.cert_thm1_universal_casimir
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.846043+00:00
-- url     : https://prove2.me/submissions/465b35e6-e60b-4809-8059-189d41ffd12c

import Mathlib
theorem solution :
    (5 * 5 - 2 * 5 - 4 = 11) ∧
    (5 * 5 + 2 * 5 - 4 = 31) ∧
    (6 * 6 - 2 * 6 - 4 = 20) ∧
    (20 + 27 + 20 = 67) ∧
    (67 - 2 = 5 * 13) := by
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
