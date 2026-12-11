-- Prove2me | solution 1 for BkmEntropicCurvature.thm06_T1_eq_T2_condition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:18:14.069789+00:00
-- url     : https://prove2.me/submissions/dd222124-c414-4ffb-b828-97618aa999f9

import Mathlib.Tactic
theorem solution (gd gu gp : Int) :
    (2 * (gd + gu) + 8 * gp = 4 * (gd + gu)) ↔ (4 * gp = gd + gu) := by omega
