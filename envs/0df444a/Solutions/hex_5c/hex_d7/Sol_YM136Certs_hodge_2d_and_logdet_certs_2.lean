-- Prove2me | solution 2 for YM136Certs.hodge_2d_and_logdet_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:07.097887+00:00
-- url     : https://prove2.me/submissions/ad9f6aaf-1f2a-45ea-b568-f5ef8a36d59e

import Mathlib
theorem solution :
    (1 + 3 == 4) = true ∧
    Nat.blt (361 * 359) (360 * 360) = true ∧
    Nat.blt (179 * 1) (15 * 12) = true := by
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
