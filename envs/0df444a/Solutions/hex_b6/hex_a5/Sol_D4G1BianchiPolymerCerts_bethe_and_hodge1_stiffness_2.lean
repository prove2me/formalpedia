-- Prove2me | solution 2 for D4G1BianchiPolymerCerts.bethe_and_hodge1_stiffness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.655054+00:00
-- url     : https://prove2.me/submissions/3654e9c4-d333-463b-a6f2-fdaf2c376d25

import Mathlib
theorem solution :
    (21 * 30 = 630) ∧
    (20 * 28 + 10 = 570) ∧
    (8 * 1536 = 12288) ∧
    (6 * 1024 = 6144) ∧
    (Nat.blt (96 * 1405) (11 * 12288) = true) ∧
    (96 = 12 * 8) := by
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
