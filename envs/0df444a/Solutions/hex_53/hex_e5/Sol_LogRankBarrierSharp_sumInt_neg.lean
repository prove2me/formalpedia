-- Prove2me | solution 1 for LogRankBarrierSharp.sumInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:58:07.643602+00:00
-- url     : https://prove2.me/submissions/3180f533-22af-4823-b0d9-8ddfef5dd619

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (f : Nat → Int) : ∀ n : Nat,
    sumInt n (fun i => -(f i)) = -(sumInt n f) := by
  intro n
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    omega
