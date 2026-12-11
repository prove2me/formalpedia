-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.diag_cross_cancellation_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:04:16.877283+00:00
-- url     : https://prove2.me/submissions/8423f15f-ccc6-4533-9e79-8dee94bf172d

import Mathlib
theorem solution (a k Rp Rm : Int) (ha : a = k + Rp - Rm) :
    a * (a - 1) - 2 * (a - 1) * Rp + 2 * a * Rm =
      k * (k - 1) + (Rp + Rm) - (Rp + Rm) * (Rp + Rm) + 4 * Rp * Rm := by
  subst ha; ring
