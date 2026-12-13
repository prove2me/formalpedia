-- Prove2me | solution 2 for QuantumMarginalMonogamy.shadow_dual_n12_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:55.808068+00:00
-- url     : https://prove2.me/submissions/540c4570-0062-445e-b710-99ec33b57d8b

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (A1 A2 A3 A4 A5 A6 : Int)
    (hS12 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + 2 * A4 - 2 * A5 + A6)
    (hW2 : 0 ≤ 66 - 33 * A1 + 9 * A2)
    (hW3 : 0 ≤ -220 + 165 * A1 - 90 * A2 + 27 * A3)
    (hW4 : 0 ≤ 495 - 495 * A1 + 405 * A2 - 243 * A3 + 81 * A4)
    (hW5 : 0 ≤ -792 + 990 * A1 - 1080 * A2 + 972 * A3 - 648 * A4 + 243 * A5)
    (hT5 : 0 ≤ 243 * A5 - 792) :
    52 ≤ 27 * A6 := by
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
