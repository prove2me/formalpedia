-- Prove2me | solution 2 for QuantumSynapticPlasticity.T16_dulac_numerator_simplified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:29.908571+00:00
-- url     : https://prove2.me/submissions/4a8ec799-4384-48ac-9019-6234bdaa7ddf

import Mathlib
theorem solution (y2 z2 : Int) :
    (1 - y2 - z2) + 3 * y2 = 1 + 2 * y2 - z2 := by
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
