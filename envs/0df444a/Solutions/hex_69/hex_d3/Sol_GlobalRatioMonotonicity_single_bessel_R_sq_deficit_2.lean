-- Prove2me | solution 2 for GlobalRatioMonotonicity.single_bessel_R_sq_deficit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:04:57.563595+00:00
-- url     : https://prove2.me/submissions/eaa81acd-2946-4ad4-93f3-5d9ce17651ed

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution (c P Q : Rat) :
    4 * c * c - 4 * (c * c * (1 - P - Q) + P * Q) = 4 * c * c * P + 4 * (c * c - P) * Q := by ring
