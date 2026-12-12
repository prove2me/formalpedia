-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm56_telescoping_ua2_boost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:50:38.863038+00:00
-- url     : https://prove2.me/submissions/b62a58da-c467-4afa-87cf-7f29acecad11

import Mathlib

theorem solution (x al ua zB q_a1b u_a2 : Int)
    (hcons : ua = zB + q_a1b + u_a2)
    (halx : al ≤ x) (hmtp : al * ua ≤ x * q_a1b) :
    al * (ua * (2 * x - al) - x * zB) ≤ x * (x * q_a1b + al * u_a2) := by
  subst hcons
  nlinarith [mul_nonneg (sub_nonneg.2 halx) (sub_nonneg.2 hmtp)]
