-- Prove2me | solution 2 for QuantumMarginalMonogamy.shadow_dual_n12_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:25.296904+00:00
-- url     : https://prove2.me/submissions/eff13378-0588-4c24-babb-541f2b14e411

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS8 : 0 ≤ 990 - 330 * A1 + 30 * A2 + 54 * A3 - 34 * A4 - 10 * A5 + 15 * A6)
    (hW2 : 0 ≤ 66 - 22 * A1 + 4 * A2)
    (hW3 : 0 ≤ -220 + 110 * A1 - 40 * A2 + 8 * A3)
    (hW4 : 0 ≤ 495 - 330 * A1 + 180 * A2 - 72 * A3 + 16 * A4)
    (hT4 : 0 ≤ 16 * A4 - 495)
    (hT5 : 0 ≤ 32 * A5 - 792) :
    165 ≤ 8 * A6 := by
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
