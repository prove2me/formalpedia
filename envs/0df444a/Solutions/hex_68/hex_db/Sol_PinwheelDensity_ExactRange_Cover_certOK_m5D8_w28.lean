-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:15.486953+00:00
-- url     : https://prove2.me/submissions/a6f3d95b-95dd-40cf-8c0c-854a06b2b982

import Definitions.hex_d3.hex_94.Def_PinwheelDensity_ExactRange_Cert_m5D8_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W28 = true := by decide +kernel
