-- Prove2me | solution 2 for LogRankBarrierSharp.quadQuot_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:59:08.891121+00:00
-- url     : https://prove2.me/submissions/4f004cf0-558e-4a4c-ae03-509e61b6141f

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (k : Nat) (c : Int) (a : Nat → Int) (m : Nat)
    (hm : 2 * k ≤ m + 1) : quadQuot k c a m = 0 := by
  unfold quadQuot
  dsimp only
  split
  · rfl
  · omega
