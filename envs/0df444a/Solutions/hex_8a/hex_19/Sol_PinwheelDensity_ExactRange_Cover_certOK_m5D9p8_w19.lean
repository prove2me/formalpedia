-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:00.999708+00:00
-- url     : https://prove2.me/submissions/e7deba96-f6b5-499a-8dd6-ddff909623a0

import Definitions.hex_00.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W19 = true := by decide +kernel
