-- Prove2me | solution 2 for YM156Certs.thm41_sun_quad_hessian_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.991412+00:00
-- url     : https://prove2.me/submissions/a1d35565-0dfb-4a27-b5dd-340b029e8a1b

import Mathlib
theorem solution :
    Nat.beq (4 * (8 - 1)) 28 = true ∧
    Nat.beq (2 * 8) 16 = true ∧
    Nat.beq (16 + 2 * 6) 28 = true ∧
    Nat.beq (4 * (6 - 1)) 20 = true ∧
    Nat.beq (12 + 2 * 4) 20 = true := by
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
