-- Prove2me | solution 2 for D4G1BianchiPolymerCerts.bianchi_and_k4_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.98132+00:00
-- url     : https://prove2.me/submissions/f9f0ef4b-50ad-4fc8-bac6-521fa78c8e8b

import Mathlib
theorem solution :
    (1536 - 128 - 3 = 1405) ∧
    (1024 - 256 - 3 = 765) ∧
    (Nat.blt (32 * 1405) (11 * 4096) = true) ∧
    (Nat.blt (2 * 255) 512 = true) ∧
    (32 * 1 = 16 * 2) ∧
    (16 * 1 = 8 * 2) ∧
    (Nat.blt 9 (2 * 5) = true) := by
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
