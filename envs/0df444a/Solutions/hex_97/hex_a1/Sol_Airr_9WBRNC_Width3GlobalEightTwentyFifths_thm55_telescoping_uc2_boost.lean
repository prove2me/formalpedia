-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm55_telescoping_uc2_boost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:51:50.928677+00:00
-- url     : https://prove2.me/submissions/2e08d213-e693-4c1d-8052-4525c9ad6a53

import Mathlib

theorem solution (z g1 uc zA q_c1b u_c2 : Int)
    (hcons : uc = zA + q_c1b + u_c2)
    (hg1z : g1 ≤ z) (hmtp : g1 * uc ≤ z * q_c1b) :
    g1 * (uc * (2 * z - g1) - z * zA) ≤ z * (z * q_c1b + g1 * u_c2) := by
  subst hcons
  nlinarith [mul_nonneg (sub_nonneg.2 hg1z) (sub_nonneg.2 hmtp)]
