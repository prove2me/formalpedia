-- Prove2me | solution 1 for GlobalRatioMonotonicity.rat_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:23.847523+00:00
-- url     : https://prove2.me/submissions/7528f5cd-7e0e-4a44-b80b-2bd681896811

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Mathlib.Tactic

open GlobalRatioMonotonicity


theorem solution (x : Rat) : 0 ≤ x * x := by exact mul_self_nonneg x
