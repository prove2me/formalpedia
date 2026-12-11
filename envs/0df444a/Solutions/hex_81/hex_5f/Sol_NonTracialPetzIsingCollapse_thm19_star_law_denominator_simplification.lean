-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm19_star_law_denominator_simplification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:57:23.058181+00:00
-- url     : https://prove2.me/submissions/1159dd7a-5667-415a-a8e7-abd699f6c934

import Mathlib.Tactic
theorem solution (s k : Int) :
    (2 * s + k) * (2 * s + k) - k * k = 4 * s * (s + k) := by ring
