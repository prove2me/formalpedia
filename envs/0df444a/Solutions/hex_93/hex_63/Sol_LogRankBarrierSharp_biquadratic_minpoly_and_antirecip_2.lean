-- Prove2me | solution 2 for LogRankBarrierSharp.biquadratic_minpoly_and_antirecip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:01:22.394628+00:00
-- url     : https://prove2.me/submissions/9bad461c-6bac-436d-bbb1-8cc8c1f59770

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution :
    allDistinctBy Z23.eqBool biquadConjs = true ∧
    biquadConjs.all (fun z => Z23.eqBool (Z23.evalPoly polyB4 z) Z23.zero) = true ∧
    Z23.mul (Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, 1, 0⟩) (Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, -1, 0⟩) = ⟨-1, 0, 0, 0⟩ ∧
    ([0, 1, 2, 3, 4].all (fun i =>
      intEqBool (((-1 : Int) ^ i) * (polyB4.getD i 0)) (polyB4.getD (4 - i) 0))) = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩
