-- Prove2me | solution 3 for SchattenCrouzeix.clifford_cl2_nilpotent_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:20.778919+00:00
-- url     : https://prove2.me/submissions/dafa3ae3-e207-45ef-bc8e-412f61740d6d

import Mathlib
import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix
theorem solution :
    ((1 : Int) * 1 - 0 * 0 + (0 * 0 - 1 * 1) = 0) ∧
    ((1 : Int) * 0 + 0 * 1 + (0 * (-1) + 1 * 0) = 0) ∧
    ((1 : Int) * 1 + 0 * 0 + (0 * 0 + 1 * 1) + (0 * 0 + 1 * 1) + ((-1) * (-1) + 0 * 0) = 4) := by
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
