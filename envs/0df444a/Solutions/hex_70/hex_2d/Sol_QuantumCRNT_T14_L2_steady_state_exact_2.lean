-- Prove2me | solution 2 for QuantumCRNT.T14_L2_steady_state_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.360761+00:00
-- url     : https://prove2.me/submissions/90c81403-c36e-4e07-aa32-274e2e6e3cfd

import Mathlib
theorem solution (k12 k21 Om g : Int) :
    (4 * (Om * Om) + 2 * g * k21 + k12 * k21 + k21 * k21) +
    (4 * (Om * Om) + 2 * g * k12 + k12 * k12 + k12 * k21) =
    8 * (Om * Om) + 2 * g * k12 + 2 * g * k21 + k12 * k12 + 2 * (k12 * k21) + k21 * k21 := by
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
