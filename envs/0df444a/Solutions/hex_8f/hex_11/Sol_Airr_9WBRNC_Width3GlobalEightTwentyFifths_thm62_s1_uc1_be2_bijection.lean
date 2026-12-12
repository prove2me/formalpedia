-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:21.417401+00:00
-- url     : https://prove2.me/submissions/5f29b1ae-7063-46ac-8487-489898261eed

import Mathlib

theorem solution (uc uc1 q_c1b uc2 be2 : Int)
    (hcons : uc = uc1 + q_c1b + uc2) (hu2 : 0 ≤ uc2) (hbij : be2 ≤ q_c1b) :
    uc1 + be2 ≤ uc := by omega
