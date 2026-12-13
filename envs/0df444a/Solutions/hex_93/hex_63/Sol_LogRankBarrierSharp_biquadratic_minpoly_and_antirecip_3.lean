-- Prove2me | solution 3 for LogRankBarrierSharp.biquadratic_minpoly_and_antirecip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.512125+00:00
-- url     : https://prove2.me/submissions/228602de-fb5f-43be-b32c-1ca980524f27

import Mathlib
import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat
theorem solution :
    allDistinctBy Z23.eqBool biquadConjs = true ∧
    biquadConjs.all (fun z => Z23.eqBool (Z23.evalPoly polyB4 z) Z23.zero) = true ∧
    Z23.mul (Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, 1, 0⟩) (Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, -1, 0⟩) = ⟨-1, 0, 0, 0⟩ ∧
    ([0, 1, 2, 3, 4].all (fun i =>
      intEqBool (((-1 : Int) ^ i) * (polyB4.getD i 0)) (polyB4.getD (4 - i) 0))) = true := by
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
