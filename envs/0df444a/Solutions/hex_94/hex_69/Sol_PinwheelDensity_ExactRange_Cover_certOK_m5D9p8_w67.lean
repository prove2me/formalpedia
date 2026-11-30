-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:25.793586+00:00
-- url     : https://prove2.me/submissions/5167947e-13f9-47c0-b089-f0fbe967698a

import Definitions.hex_1b.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W67 = true := by decide +kernel
