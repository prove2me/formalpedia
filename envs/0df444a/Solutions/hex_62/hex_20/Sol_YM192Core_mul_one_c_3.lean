-- Prove2me | solution 3 for YM192Core.mul_one_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:31.182511+00:00
-- url     : https://prove2.me/submissions/454e479a-e6cc-458e-be28-99be4e271863

import Mathlib
theorem solution (a : Nat) : a * 1 = a := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
