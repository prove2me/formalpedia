-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm07_alpha_loc_strictly_above_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:59:14.137076+00:00
-- url     : https://prove2.me/submissions/287e5752-b107-412f-9ef7-eed1b01bd800

import Mathlib.Tactic
theorem solution (a d : Int) (ha : a > 0) (had : a < d) :
    (2 * a - d) * (2 * a - d) < d * d := by nlinarith
