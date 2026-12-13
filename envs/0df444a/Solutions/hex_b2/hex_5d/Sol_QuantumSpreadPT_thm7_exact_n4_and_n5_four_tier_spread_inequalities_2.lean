-- Prove2me | solution 2 for QuantumSpreadPT.thm7_exact_n4_and_n5_four_tier_spread_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:57.754819+00:00
-- url     : https://prove2.me/submissions/b32e3414-8f3e-413e-aa76-39c934a6a688

import Mathlib
import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ
theorem solution :
    (17 < 20 ∧ (20 - 12) * (20 - 12) < 64 * 2 ∧ 64 * 2 < (24 - 12) * (24 - 12)) ∧
    (28 < 33 ∧ (33 - 20) * (33 - 20) < 64 * 5 ∧ 64 * 5 < (40 - 20) * (40 - 20)) := by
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
