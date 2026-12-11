-- Prove2me | solution 1 for BkmEntropicCurvature.thm13_five_way_separation_rational_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:16:19.037613+00:00
-- url     : https://prove2.me/submissions/733fe154-ffe9-4d8d-9625-cf6fd8a9dd2f

import Mathlib.Tactic
theorem solution : (2 * 7 < 3 * 5) /\ (5 * 69 < 7 * 50) /\ (50 < 69) := by norm_num
