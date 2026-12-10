-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c13_10mbps_het_forbidden_zero_loss
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:15:01.457868+00:00
-- url     : https://prove2.me/submissions/b35b880f-67fa-4100-bb2e-9e79227d86e7

import Mathlib.Tactic.NormNum

theorem solution :
    10 * 1000 < 32609 := by
  norm_num
