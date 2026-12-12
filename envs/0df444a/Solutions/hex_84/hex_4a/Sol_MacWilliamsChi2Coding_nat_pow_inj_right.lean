-- Prove2me | solution 1 for MacWilliamsChi2Coding.nat_pow_inj_right
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:33:42.302291+00:00
-- url     : https://prove2.me/submissions/645f23f9-35e8-4c41-bf94-941bfc66b6c5

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q a b : Nat) (hq : 2 ≤ q) (h : q ^ a = q ^ b) : a = b := by
  exact (Nat.pow_right_inj hq).mp h
