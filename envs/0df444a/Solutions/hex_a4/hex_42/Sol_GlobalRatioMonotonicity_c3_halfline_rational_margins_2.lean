-- Prove2me | solution 2 for GlobalRatioMonotonicity.c3_halfline_rational_margins
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:40:03.630765+00:00
-- url     : https://prove2.me/submissions/70a860a6-b8d5-43cf-871b-df8f1bed8793

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution :
    (3 / 8 : Rat) < (27 / 64 : Rat) * (97 / 100) - (4 / 125 : Rat) * ((51 / 50) * (51 / 50)) ∧
    948 * 125 * 5040 < 18 ^ 7 := by
  grind
