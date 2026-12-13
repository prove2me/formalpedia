-- Prove2me | solution 3 for QuantumBiologicalClocks.T28_n3_symmetric_trap_below_classical_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:29.973824+00:00
-- url     : https://prove2.me/submissions/4cfa4801-f772-4ab3-a56d-64990af1d9d4

import Mathlib
theorem solution :
    92 < 3 * 43 := by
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
