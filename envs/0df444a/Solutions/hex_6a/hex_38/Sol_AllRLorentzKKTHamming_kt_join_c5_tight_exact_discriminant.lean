-- Prove2me | solution 1 for AllRLorentzKKTHamming.kt_join_c5_tight_exact_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:44:18.879637+00:00
-- url     : https://prove2.me/submissions/88226b22-86f5-4d5d-af16-35726a7c2b9e

import Mathlib
theorem solution (t : Int) :
    0 < 25 * t ^ 2 - 70 * t + 85 := by nlinarith [sq_nonneg (5*t - 7)]
