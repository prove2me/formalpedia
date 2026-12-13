-- Prove2me | solution 2 for LogRankBarrierSharp.gl2z_d6_subgroup_order_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.684534+00:00
-- url     : https://prove2.me/submissions/531b8984-41ca-4420-92bd-3fa7302047b2

import Mathlib
import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat
theorem solution :
    d6Group.length = 12 ∧
    allDistinctBy Mat2Int.eqBool d6Group = true ∧
    Mat2Int.pow d6R 6 = Mat2Int.id ∧
    Mat2Int.mul d6S d6S = Mat2Int.id ∧
    Mat2Int.mul (Mat2Int.mul d6S d6R) d6S = Mat2Int.pow d6R 5 ∧
    d6Group.all (fun M => intEqBool M.det 1 || intEqBool M.det (-1)) = true ∧
    d6Group.all (fun A => d6Group.all (fun B => listContainsBy Mat2Int.eqBool d6Group (Mat2Int.mul A B))) = true := by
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
