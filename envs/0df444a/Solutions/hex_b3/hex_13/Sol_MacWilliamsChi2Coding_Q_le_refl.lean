-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.le_refl
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:36:51.900802+00:00
-- url     : https://prove2.me/submissions/64148448-f908-4f5e-9584-677546654148

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (a : Q) : Q.le a a := by
  exact Int.le_refl _
