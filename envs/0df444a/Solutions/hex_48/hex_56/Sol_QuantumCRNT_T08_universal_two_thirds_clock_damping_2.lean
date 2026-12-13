-- Prove2me | solution 2 for QuantumCRNT.T08_universal_two_thirds_clock_damping
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:43.138937+00:00
-- url     : https://prove2.me/submissions/91351a4f-d9fc-49b5-b9a0-b00a4000ee2b

import Mathlib
theorem solution (km w : Int) :
    (-2) * km + 2 * km = 0 ∧ (-2) * (-6 * w) + (-12 * w) = 0 := by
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
