-- Prove2me | solution 2 for Airr_9Q3TDC.le_refl_z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:29.968279+00:00
-- url     : https://prove2.me/submissions/e6713a42-52cc-4656-8e81-6b2fddae20cf

import Mathlib
theorem solution (n : Nat) : n ≤ n := by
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
