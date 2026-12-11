-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm13_optical_bloch_G1_block_dets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:02.348283+00:00
-- url     : https://prove2.me/submissions/daf9b8b6-dfb1-49e4-baed-fe9567d7dc5b

import Mathlib

theorem solution (gd gu gp : Int) :
    ((gd + 4 * gp) * (2 * gd) - 2 * (gd * gd) = 8 * gd * gp) /\
    ((gu + 4 * gp) * (2 * gu) - 2 * (gu * gu) = 8 * gu * gp) := by
  constructor <;> ring
