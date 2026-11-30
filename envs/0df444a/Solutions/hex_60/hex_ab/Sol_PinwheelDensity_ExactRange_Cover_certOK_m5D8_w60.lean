-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.227667+00:00
-- url     : https://prove2.me/submissions/e464d9d7-9ac4-4c58-82f2-f8bfcce4ee97

import Definitions.hex_25.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W60 = true := by decide +kernel
