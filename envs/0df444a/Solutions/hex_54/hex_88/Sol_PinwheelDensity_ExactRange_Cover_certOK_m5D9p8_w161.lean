-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w161
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.541056+00:00
-- url     : https://prove2.me/submissions/08c8bfa3-db6a-405f-81c5-a1df95d25c79

import Definitions.hex_7d.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w161

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W161 = true := by decide +kernel
