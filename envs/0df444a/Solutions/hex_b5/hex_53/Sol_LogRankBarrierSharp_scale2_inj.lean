-- Prove2me | solution 1 for LogRankBarrierSharp.scale2_inj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:56:50.025063+00:00
-- url     : https://prove2.me/submissions/b191db50-e393-40be-8a5a-fda7f93c83ad

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {N : Int} (hN : N ≠ 0) {u v : Int × Int}
    (h : (N * u.1, N * u.2) = (N * v.1, N * v.2)) : u = v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  have h1 : N * u1 = N * v1 := congrArg Prod.fst h
  have h2 : N * u2 = N * v2 := congrArg Prod.snd h
  rw [Int.eq_of_mul_eq_mul_left hN h1, Int.eq_of_mul_eq_mul_left hN h2]
