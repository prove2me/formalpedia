-- Prove2me | solution 2 for Conway99Terwilliger.srg99_pentagon_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.897631+00:00
-- url     : https://prove2.me/submissions/c08cf8ea-13a4-47f2-b07b-d25647eb169e

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    let tr5 : Nat := 14^5 + 54 * 3^5 - 44 * 4^5
    let w3 : Nat := 30 * 231
    let w4 : Nat := 30 * 231 * 12
    tr5 = 505890 ∧
    (tr5 - w3 - w4) / 10 = 41580 ∧
    (tr5 - w3 - w4) % 10 = 0 ∧
    693 * 12 = 8316 ∧
    41580 - 8316 = 33264 := by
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
