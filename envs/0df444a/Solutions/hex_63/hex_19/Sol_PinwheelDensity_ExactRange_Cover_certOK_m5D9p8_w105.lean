-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w105
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.921207+00:00
-- url     : https://prove2.me/submissions/ff3f8d90-e156-4d22-8253-e03ecaffe3d7

import Definitions.hex_40.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w105

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W105 = true := by decide +kernel
