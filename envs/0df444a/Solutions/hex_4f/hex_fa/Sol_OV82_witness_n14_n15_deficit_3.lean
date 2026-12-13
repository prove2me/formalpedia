-- Prove2me | solution 3 for OV82.witness_n14_n15_deficit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.852091+00:00
-- url     : https://prove2.me/submissions/f51c95f9-bfe5-4ac5-8939-968fc798c076

import Mathlib
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82
theorem solution :
    (let r14 := pascalRow 14
     let r15 := pascalRow 15
     checkRowMoment r14 0 [4, 5, 8, 9] &&
     checkRowMoment r14 1 [4, 5, 8, 9] &&
     checkRowMoment r15 0 [5, 6, 9, 10] &&
     checkRowMoment r15 1 [5, 6, 9, 10] &&
     checkRowMoment r15 2 [5, 6, 9, 10]) = true := by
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
