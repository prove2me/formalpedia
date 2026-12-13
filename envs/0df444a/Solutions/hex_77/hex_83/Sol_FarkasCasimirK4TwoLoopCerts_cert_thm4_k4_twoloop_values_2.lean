-- Prove2me | solution 2 for FarkasCasimirK4TwoLoopCerts.cert_thm4_k4_twoloop_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.19571+00:00
-- url     : https://prove2.me/submissions/a3f09aca-b8ca-4499-adae-c485ebf01945

import Mathlib
theorem solution :
    (8 * (18 - 9) * 8 = 3 * (64 * 3)) ∧
    (8 * (27 + 3 - 24) * 8 = 3 * 128) ∧
    (15 * (32 - 9) = 345) ∧
    (15 * (48 + 3 - 32) = 285) ∧
    (Nat.blt 345 (2 * 285) = true) ∧
    (24 * (50 - 9) = 8 * 123) ∧
    (24 * (75 + 3 - 40) = 16 * 57) ∧
    (Nat.blt 123 (5 * 57) = true) := by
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
