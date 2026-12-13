-- Prove2me | solution 2 for FrontierF135.dim_shift_parity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:56.84661+00:00
-- url     : https://prove2.me/submissions/f6bae09b-075c-4c45-b9a3-41fa2c36ff82

import Mathlib
theorem solution (d : Nat) :
    (d % 2 = 0 → (d - 1 + 1) % 2 = 0 ∨ d = 0) ∧ (d % 2 = 1 → (d - 1 + 1) % 2 = 1) := by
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
