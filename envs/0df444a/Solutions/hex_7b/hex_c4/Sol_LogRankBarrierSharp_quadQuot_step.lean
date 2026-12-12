-- Prove2me | solution 1 for LogRankBarrierSharp.quadQuot_step
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:54:56.348897+00:00
-- url     : https://prove2.me/submissions/e28c842c-cefc-41be-aa9a-aa787ee73979

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp

theorem solution (k : Nat) (c : Int) (a : Nat → Int) (m : Nat)
    (hm : m + 1 < 2 * k) : quadQuot k c a m = a (m + 2) + c * quadQuot k c a (m + 2) := by
  rw [quadQuot, if_neg (Nat.not_le.mpr hm)]
