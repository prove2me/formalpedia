-- Prove2me | solution 2 for Airr_8BJV10.qsqrt13_norm_q5_kills_all_except_2_3_5_13_23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:00.256484+00:00
-- url     : https://prove2.me/submissions/187fa336-f8da-4c0e-9409-f2ada1b8377b

import Mathlib
import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10
theorem solution :
    (∀ i : Fin 9,
      let t : Int := (i.val : Int) - 4
      let v := (t ^ 2 - 13).natAbs
      v = 3 ∨ v = 4 ∨ v = 9 ∨ v = 12 ∨ v = 13) ∧
    ((6 : Int) ^ 2 - 13 = 23) := by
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
