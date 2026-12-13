-- Prove2me | solution 2 for QuantumGeneRegulation.T13_s_crit_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.332698+00:00
-- url     : https://prove2.me/submissions/4a39d3c2-29ec-4145-9120-248a4a5a7b14

import Mathlib
theorem solution :
    ((2 * 2095 * 2095 * 2095 * 2095 - 12 * 2095 * 2095 * 2095 * 1000 +
      19 * 2095 * 2095 * 1000000 - 6 * 2095 * 1000000000 + 1000000000000 : Int) > 0) ∧
    ((2 * 2096 * 2096 * 2096 * 2096 - 12 * 2096 * 2096 * 2096 * 1000 +
      19 * 2096 * 2096 * 1000000 - 6 * 2096 * 1000000000 + 1000000000000 : Int) < 0) := by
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
