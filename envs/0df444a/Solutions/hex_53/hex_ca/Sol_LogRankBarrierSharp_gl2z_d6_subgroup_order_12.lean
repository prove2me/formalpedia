-- Prove2me | solution 1 for LogRankBarrierSharp.gl2z_d6_subgroup_order_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:54:25.259867+00:00
-- url     : https://prove2.me/submissions/54cf7a7d-4328-4d6e-ac30-8f9e5557a057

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
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
