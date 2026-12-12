-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:34:23.899618+00:00
-- url     : https://prove2.me/submissions/a7f68fd8-32fe-46bd-95d2-2c2a736e248e

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl
