-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w113
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:07.407046+00:00
-- url     : https://prove2.me/submissions/549ad83b-cab5-4c71-aec3-9c4a618daee9

import Definitions.hex_96.hex_47.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w113

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W113 = true := by decide +kernel
