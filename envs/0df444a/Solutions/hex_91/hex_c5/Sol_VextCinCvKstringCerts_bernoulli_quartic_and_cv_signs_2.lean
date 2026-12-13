-- Prove2me | solution 2 for VextCinCvKstringCerts.bernoulli_quartic_and_cv_signs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.529631+00:00
-- url     : https://prove2.me/submissions/639d6ebe-d3d2-46a6-a7b5-362b65d783ee

import Mathlib
theorem solution :
    (1 + 2 = 3) ∧
    (8 * 6 = 48) ∧
    (4 * (16 + 1) - 4 * 16 = 4) ∧
    (5 * (25 + 1) - 5 * 20 = 30) ∧
    (6 * (36 + 1) - 6 * 24 = 78) ∧
    (2 * 12 = 24) ∧
    (Nat.blt 0 4 = true) := by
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
