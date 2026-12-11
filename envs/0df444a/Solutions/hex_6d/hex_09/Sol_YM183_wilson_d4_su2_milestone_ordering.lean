-- Prove2me | solution 1 for YM183.wilson_d4_su2_milestone_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:44:20.282082+00:00
-- url     : https://prove2.me/submissions/0724205a-f126-43c0-ad87-5e574353aa4a

import Mathlib.Tactic

theorem solution :
    (9 * 31416 < 128 * 22090) ∧
    (22090 * 1177 < 26000 * 1000) ∧
    (26000 < 29501) ∧
    (29501 < 30983) ∧
    (30983 < 31470) ∧
    (31470 < 31670) ∧
    (31670 < 33490) ∧
    (31670 * 10000 > 9456 * 33490) := by norm_num
