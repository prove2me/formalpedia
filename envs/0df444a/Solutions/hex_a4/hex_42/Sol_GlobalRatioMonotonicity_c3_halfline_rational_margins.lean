-- Prove2me | solution 1 for GlobalRatioMonotonicity.c3_halfline_rational_margins
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:34:38.822432+00:00
-- url     : https://prove2.me/submissions/afbf83a7-58b9-4ec3-891b-761bf0d54bbc

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution : (3 / 8 : Rat) < (27 / 64 : Rat) * (97 / 100) - (4 / 125 : Rat) * ((51 / 50) * (51 / 50)) ∧
    948 * 125 * 5040 < 18 ^ 7 := by norm_num
