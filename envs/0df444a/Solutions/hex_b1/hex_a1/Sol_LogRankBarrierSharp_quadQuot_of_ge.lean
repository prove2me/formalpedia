-- Prove2me | solution 1 for LogRankBarrierSharp.quadQuot_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:56:24.454592+00:00
-- url     : https://prove2.me/submissions/b7bc35c7-8c64-4055-80ab-33ea72c75bca

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp

theorem solution (k : Nat) (c : Int) (a : Nat → Int) (m : Nat)
    (hm : 2 * k ≤ m + 1) : quadQuot k c a m = 0 := by
  rw [quadQuot, if_pos hm]
