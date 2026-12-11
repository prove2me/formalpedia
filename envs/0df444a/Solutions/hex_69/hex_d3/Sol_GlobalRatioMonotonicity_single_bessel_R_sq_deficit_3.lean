-- Prove2me | solution 3 for GlobalRatioMonotonicity.single_bessel_R_sq_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:34:21.187151+00:00
-- url     : https://prove2.me/submissions/b9d11df7-e48e-4759-8485-57565dd58839

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (c P Q : Rat) :
    4 * c * c - 4 * (c * c * (1 - P - Q) + P * Q) = 4 * c * c * P + 4 * (c * c - P) * Q := by
  grind
