-- Prove2me | solution 1 for AllRLorentzKKTHamming.kt_join_c5_infinite_family_below_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:44:53.383699+00:00
-- url     : https://prove2.me/submissions/1a1d6755-085c-4531-adff-57c2d4a17b48

import Mathlib
theorem solution (t : Int) :
    0 < 25 * t ^ 2 - 55 * t + 120 := by nlinarith [sq_nonneg (10*t - 11)]
