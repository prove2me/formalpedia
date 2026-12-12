-- Prove2me | solution 1 for LogRankBarrierSharp.int_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:57:47.750831+00:00
-- url     : https://prove2.me/submissions/98cee177-14fd-43e9-8531-218758636f74

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp

theorem solution {c : Int} (hc : c ≠ 0) : ∀ n : Nat, c ^ n ≠ 0 := by
  exact fun _ => Int.pow_ne_zero hc
