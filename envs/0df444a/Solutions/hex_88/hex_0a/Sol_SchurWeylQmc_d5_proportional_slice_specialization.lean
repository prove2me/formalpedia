-- Prove2me | solution 1 for SchurWeylQmc.d5_proportional_slice_specialization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:11:49.170717+00:00
-- url     : https://prove2.me/submissions/f6d5a09f-3135-4d72-8a9b-3e8281820717

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (x : Int) :
    let a := 2 * (2 * x) + x
    2 * a + x * (2 - x) = -x * x + 12 * x := by
  grind
