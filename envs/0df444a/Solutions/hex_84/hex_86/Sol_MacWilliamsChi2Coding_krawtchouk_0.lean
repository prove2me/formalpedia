-- Prove2me | solution 1 for MacWilliamsChi2Coding.krawtchouk_0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:35:13.596858+00:00
-- url     : https://prove2.me/submissions/ff78276e-275f-420f-8a42-c58628829a19

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q x : Nat) : krawtchouk n q 0 x = 1 := by
  simp [krawtchouk, sumRange, intPow, choose_zero_right]
