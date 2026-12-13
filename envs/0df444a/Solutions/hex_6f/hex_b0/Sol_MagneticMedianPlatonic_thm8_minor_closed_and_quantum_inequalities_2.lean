-- Prove2me | solution 2 for MagneticMedianPlatonic.thm8_minor_closed_and_quantum_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.740064+00:00
-- url     : https://prove2.me/submissions/2b1aaa78-9fb2-4da9-acac-c5d80a0ecefd

import Mathlib
theorem solution :
    (4 < 8) ∧
    (1 < 2) ∧
    (2 < 3) ∧
    (3 < 8) ∧
    (9 * 4 = 2 * 18) ∧
    (4 < 5) ∧
    (5 < 6) ∧
    (4 * (2 * 5 - 3) < 4 * 2 * 5) := by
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
