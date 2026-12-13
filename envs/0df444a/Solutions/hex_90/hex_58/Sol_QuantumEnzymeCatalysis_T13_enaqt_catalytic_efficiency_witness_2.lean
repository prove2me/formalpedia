-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T13_enaqt_catalytic_efficiency_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:15.078567+00:00
-- url     : https://prove2.me/submissions/6860c452-1fb0-46c3-8beb-07d0d9dbf53f

import Mathlib
theorem solution :
    (2 * (4 + 9) * 1 + 2 * 1 * 2 = 30) ∧ (2 * 15 = 30) ∧
    (2 * (9 + 9) * 1 + 3 * 1 * 2 = 42) ∧ (3 * 14 = 42) ∧ (14 < 15) := by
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
