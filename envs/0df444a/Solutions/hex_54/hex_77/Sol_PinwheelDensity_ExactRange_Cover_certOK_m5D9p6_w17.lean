-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:23.776043+00:00
-- url     : https://prove2.me/submissions/edd8b3c2-4185-4445-89c0-34839d5f6002

import Definitions.hex_3b.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W17 = true := by decide +kernel
