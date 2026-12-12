-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.concave_quad_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:23.022654+00:00
-- url     : https://prove2.me/submissions/b554c5d9-9078-4a8e-8eee-6c03d615a380

import Mathlib

theorem solution (K M c c_lo c_hi : Int) :
    (c_hi - c_lo) * ((K + 8 * c) * (M - c))
     = (c_hi - c) * ((K + 8 * c_lo) * (M - c_lo))
     + (c - c_lo) * ((K + 8 * c_hi) * (M - c_hi))
     + 8 * ((c_hi - c) * (c - c_lo) * (c_hi - c_lo)) := by ring
