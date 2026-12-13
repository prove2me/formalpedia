-- Prove2me | solution 3 for QuantumSynapticPlasticity.T28_purity_valley_rational_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:49.580073+00:00
-- url     : https://prove2.me/submissions/c265a3e9-65f1-4a72-8ace-8dca400a1f35

import Mathlib
theorem solution :
    (32 - 1 = 31) ∧
    (200 - 16 = 184) ∧
    (8 - 1 = 7) ∧
    (200 - 36 = 164) := by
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
