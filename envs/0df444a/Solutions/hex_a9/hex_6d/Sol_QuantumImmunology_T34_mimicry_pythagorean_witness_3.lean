-- Prove2me | solution 3 for QuantumImmunology.T34_mimicry_pythagorean_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.959933+00:00
-- url     : https://prove2.me/submissions/02e40622-8fc3-4bc9-badc-be5ff36d6d0b

import Mathlib
theorem solution :
    -- With x* = 4/5, sin^2 = 1/5, cos = 2/sqrt(5), sin = 1/sqrt(5):
    -- 5*A = 3*[[4, 2], [2, 1]] - 5*[[5, 0], [0, 0]] = [[-13, 6], [6, 3]]
    -- Check eigenvalue a5 = 5 (i.e. a+ = 1):
    -- (-13)*(1) + 6*(3) = 5 = 5*(1), 6*(1) + 3*(3) = 15 = 5*(3)!
    -- Autoimmunity R_auto = 1^2 / (1^2 + 3^2) = 1/10!
    ((-13 : Int) * 1 + 6 * 3 = 5 * 1) ∧
    (6 * 1 + 3 * 3 = 5 * 3) ∧
    (1 * 1 + 3 * 3 = 10) := by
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
