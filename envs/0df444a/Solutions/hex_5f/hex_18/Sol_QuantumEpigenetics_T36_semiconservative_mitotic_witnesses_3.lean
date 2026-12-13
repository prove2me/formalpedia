-- Prove2me | solution 3 for QuantumEpigenetics.T36_semiconservative_mitotic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:13.039365+00:00
-- url     : https://prove2.me/submissions/6c3f0c05-1fb9-4685-9421-edb4dabb7c3e

import Mathlib
theorem solution :
    (2 * 3 - 1 = 5 ∧ 3 + 1 = 4) ∧
    (2 * 4 - 1 = 7 ∧ 4 + 1 = 5) ∧
    (2 * 5 - 1 = 9 ∧ 5 + 1 = 6 ∧ 9 * 2 = 3 * 6) := by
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
