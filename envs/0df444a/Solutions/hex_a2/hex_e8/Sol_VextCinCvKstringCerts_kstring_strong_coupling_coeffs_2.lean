-- Prove2me | solution 2 for VextCinCvKstringCerts.kstring_strong_coupling_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:08.191624+00:00
-- url     : https://prove2.me/submissions/3bac2a1a-b93a-48b1-839d-51aa46ee8400

import Mathlib
theorem solution :
    (4 * 36 = 144) ∧
    (6 * 64 = 384) ∧
    (4 * 25 = 100) ∧
    (6 * 100 = 600) ∧
    (2 * 10 * 100 = 2000) ∧
    (9 * 400 = 3600) := by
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
