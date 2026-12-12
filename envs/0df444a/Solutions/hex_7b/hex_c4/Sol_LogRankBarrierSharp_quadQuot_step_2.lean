-- Prove2me | solution 2 for LogRankBarrierSharp.quadQuot_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:59:20.267087+00:00
-- url     : https://prove2.me/submissions/59caaad1-d81f-4d5b-862c-a816b3a972b2

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (k : Nat) (c : Int) (a : Nat → Int) (m : Nat)
    (hm : m + 1 < 2 * k) : quadQuot k c a m = a (m + 2) + c * quadQuot k c a (m + 2) := by
  conv => lhs; unfold quadQuot
  dsimp only
  split
  · omega
  · rfl
