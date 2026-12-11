-- Prove2me | solution 1 for GlobalRatioMonotonicity.phi_min_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:33:28.584821+00:00
-- url     : https://prove2.me/submissions/be49b6d2-98aa-4fda-889a-0504b356f5c2

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (u : Rat) : -9 / 8 ≤ 2 * u * u - u - 1 := by nlinarith [sq_nonneg (u - 1/4)]
