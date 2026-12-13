-- Prove2me | solution 2 for PEnergyVectorChromaticSharp.lemma21_dim3_violation_p_7_5_zero_axiom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.105014+00:00
-- url     : https://prove2.me/submissions/25d38216-97fe-4780-9f3c-239c6410d3f7

import Mathlib
import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp
theorem solution :
    (33 + 833 = 866 ∧
     (50 + 1) * 33 + (100 - 1) * 833 - 50 * 866 = 50 * 817 ∧
     (50 + 1) * 33 = 1 * (866 + 817)) ∧
    (9769 ^ 5 * 866 ^ 2 ≤ 817 ^ 2 * 10000 ^ 5 ∧
     1 ^ 7 * 10000 ^ 5 ≤ 42 ^ 5 * 50 ^ 7 ∧
     49 ^ 7 * 10000 ^ 5 ≤ 9722 ^ 5 * 50 ^ 7 ∧
     42 + 9722 < 9769) := by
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
