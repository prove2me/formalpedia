-- Prove2me | solution 3 for QuantumAllostery.T21_goldilocks_K2_beats_K1_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:30.769245+00:00
-- url     : https://prove2.me/submissions/c8f5ef20-49d5-4fab-a3c0-3e57595153fa

import Mathlib
theorem solution :
    (32 : Int) < 36 := by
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
