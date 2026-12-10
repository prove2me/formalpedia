-- Prove2me | solution 2 for MitoPolaritonChannelCapacityCert.cert_c14_10mbps_holevo_vs_het_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:16:35.07374+00:00
-- url     : https://prove2.me/submissions/9bc18a72-e77d-4a70-a094-9fae147adb83

import Mathlib.Tactic.NormNum

theorem solution :
    358 * 2790 < 10 * 100000 /\
    10 * 100000 < 359 * 2790 /\
    10 * 1000 < 32609 := by
  norm_num
