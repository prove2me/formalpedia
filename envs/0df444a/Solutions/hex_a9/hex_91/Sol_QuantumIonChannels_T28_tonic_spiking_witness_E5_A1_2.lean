-- Prove2me | solution 2 for QuantumIonChannels.T28_tonic_spiking_witness_E5_A1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:08.615939+00:00
-- url     : https://prove2.me/submissions/7b9ca477-9132-4cba-88a1-12201be7b669

import Mathlib
theorem solution :
    let tr20 : Int := 10 - 5 - 4
    let det400 : Int := 20 * (10 - (10 - 5)) / 5
    tr20 = 1 ∧ det400 = 20 ∧ tr20 * tr20 < 4 * det400 := by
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
