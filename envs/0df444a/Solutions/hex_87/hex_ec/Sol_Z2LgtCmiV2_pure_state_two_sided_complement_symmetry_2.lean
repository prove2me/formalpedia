-- Prove2me | solution 2 for Z2LgtCmiV2.pure_state_two_sided_complement_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:09.319498+00:00
-- url     : https://prove2.me/submissions/f378e859-9e1b-4a45-b11f-2c618bb0c299

import Mathlib
import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2
theorem solution
    (sAB sBC sB sABC sABp sBCp sBp sABCp : Int)
    (h1 : sAB = sBCp) (h2 : sBC = sABp) (h3 : sB = sABCp) (h4 : sABC = sBp) :
    (sAB + sBC - sB - sABC) = (sABp + sBCp - sBp - sABCp) := by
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
