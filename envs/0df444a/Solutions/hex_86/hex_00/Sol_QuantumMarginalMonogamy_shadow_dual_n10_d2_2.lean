-- Prove2me | solution 2 for QuantumMarginalMonogamy.shadow_dual_n10_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.004482+00:00
-- url     : https://prove2.me/submissions/6dc163fb-c6a8-4ad2-b423-f96fde16c041

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (A1 A2 A3 A4 A5 : Int)
    (hS10 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - A5)
    (hS8 : 0 ≤ 90 - 54 * A1 + 26 * A2 - 6 * A3 - 6 * A4 + 5 * A5)
    (hW2 : 0 ≤ 45 - 18 * A1 + 4 * A2)
    (hW3 : 0 ≤ -120 + 72 * A1 - 32 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 120) :
    12 ≤ A5 := by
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
