-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm20_star_exact_squared_slopes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:58:18.841483+00:00
-- url     : https://prove2.me/submissions/ee71eb7c-a9ad-4973-9317-785b255aa84b

import Mathlib.Tactic
theorem solution :
    (1 * 1 : Int) * 2 = 1 * (1 + 1) ∧
    (2 * 2 : Int) * 3 = 4 * (2 + 1) ∧
    (3 * 3 : Int) * 4 = 9 * (3 + 1) ∧
    (8 * 8 : Int) * 9 = 64 * (8 + 1) := by norm_num
