-- Prove2me | solution 2 for D4InfVolCerts.cert_thm4_sun_softening_table
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.171266+00:00
-- url     : https://prove2.me/submissions/e47f2952-efb8-4fca-a804-74e5e9b0d33a

import Mathlib
theorem solution :
    (64 * 2 = 128) ∧
    (64 * 3 = 192) ∧
    (64 * 4 = 256) ∧
    (64 * 5 = 320) ∧
    (Nat.blt 128 192 = true) ∧
    (Nat.blt 192 256 = true) ∧
    (Nat.blt 256 320 = true) := by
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
