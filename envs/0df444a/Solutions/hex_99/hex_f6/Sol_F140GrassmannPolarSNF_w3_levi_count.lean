-- Prove2me | solution 1 for F140GrassmannPolarSNF.w3_levi_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:39:11.301478+00:00
-- url     : https://prove2.me/submissions/c8827bf2-f468-4ef8-b0d3-500a11e95381

import Mathlib.Tactic

theorem solution : (50 + 6 + 22 + 1 + 1 : Int) = 40 + 40 := by
  norm_num
