-- Prove2me | solution 1 for LogRankBarrierSharp.biquadratic_minpoly_and_antirecip
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T20:01:03.91014+00:00
-- url     : https://prove2.me/submissions/dc8ad680-ff8a-47ad-9a40-310391dcb5f5

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution :
    allDistinctBy Z23.eqBool biquadConjs = true ∧
    biquadConjs.all (fun z => Z23.eqBool (Z23.evalPoly polyB4 z) Z23.zero) = true ∧
    Z23.mul (Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, 1, 0⟩) (Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, -1, 0⟩) = ⟨-1, 0, 0, 0⟩ ∧
    ([0, 1, 2, 3, 4].all (fun i =>
      intEqBool (((-1 : Int) ^ i) * (polyB4.getD i 0)) (polyB4.getD (4 - i) 0))) = true := by
  decide +kernel
