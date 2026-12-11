-- Prove2me | solution 1 for GlobalRatioMonotonicity.single_bessel_R_sq_deficit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:47:35.440924+00:00
-- url     : https://prove2.me/submissions/c5115f1d-7a7e-44d8-a1e6-e00cfd8e11eb

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (c P Q : Rat) :
    4 * c * c - 4 * (c * c * (1 - P - Q) + P * Q) = 4 * c * c * P + 4 * (c * c - P) * Q := by
  ring
