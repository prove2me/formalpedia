-- Prove2me | solution 1 for LogRankBarrierSharp.b3_signComp_mem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:56:16.584235+00:00
-- url     : https://prove2.me/submissions/f44cddf8-a6d1-4a0f-b317-432569793cb8

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_e4.hex_59.Thm_LogRankBarrierSharp_b3Signs_iff
import Theorems.hex_3e.hex_ce.Thm_LogRankBarrierSharp_int_pm1_mul
import Theorems.hex_c7.hex_b8.Thm_LogRankBarrierSharp_signApply_pm1

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {p : Nat × Nat × Nat} {s t : Int × Int × Int}
    (_hp : p ∈ b3Perms) (hs : s ∈ b3Signs) (ht : t ∈ b3Signs) : signComp p s t ∈ b3Signs := by
  have ⟨h0, h1, h2⟩ := (b3Signs_iff s).mp hs
  exact (b3Signs_iff _).mpr
    ⟨int_pm1_mul h0 (signApply_pm1 ht p.1),
     int_pm1_mul h1 (signApply_pm1 ht p.2.1),
     int_pm1_mul h2 (signApply_pm1 ht p.2.2)⟩
