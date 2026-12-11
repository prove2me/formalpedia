-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm22_K2_master_cubic_h_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:40:54.350646+00:00
-- url     : https://prove2.me/submissions/e2ffafb4-b6e7-4c17-b0ed-eee74b5f47a7

import Mathlib
theorem solution (g h k : Int) :
    8 * g * g * g * h * h - 16 * g * g * h * h * k - 4 * g * g * h * h +
    32 * g * h * h * k - 16 * g * h * h - 16 * h * h * k + 12 * h * h =
    4 * h * h * (g - 1) * (g - 1) * (2 * g + 3 - 4 * k) := by ring
