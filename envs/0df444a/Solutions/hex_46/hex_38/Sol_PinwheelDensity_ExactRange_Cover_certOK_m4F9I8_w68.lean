-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w68
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:48.47413+00:00
-- url     : https://prove2.me/submissions/753c697c-4f90-430a-a835-38e964d3bd0c

import Definitions.hex_9c.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w68

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W68 = true := by decide +kernel
