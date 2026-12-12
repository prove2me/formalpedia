-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.c5_holonomy_psd_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:11:55.555706+00:00
-- url     : https://prove2.me/submissions/46afa4e0-d85c-4433-b1b1-1546f4242dca

import Mathlib

theorem solution :
    (4 : Int) ^ 2 < 2 ^ 2 * 5 := by
  norm_num
