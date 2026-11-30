-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:22.428257+00:00
-- url     : https://prove2.me/submissions/fa5ce3a7-2c7a-4fc7-a34b-d2b081ffb13d

import Definitions.hex_91.hex_36.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W25 = true := by decide +kernel
