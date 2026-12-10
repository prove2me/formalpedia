-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_c10_1kbps_holevo_horizon_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:15:49.168773+00:00
-- url     : https://prove2.me/submissions/d91b5dcb-74e8-4a2a-b6c7-7ca72048626f

import Mathlib.Tactic.NormNum

theorem solution :
    1000 * (71 * 662607015) < 10992 * (310 * 1380649 * 10) /\
    2790 * 11686 < 32609 * 1000 /\
    35842 * 2790 < 100000 * 1000 /\
    32768 < 35842 /\
    1039 * 10000 < 15 * 693147 := by
  norm_num
