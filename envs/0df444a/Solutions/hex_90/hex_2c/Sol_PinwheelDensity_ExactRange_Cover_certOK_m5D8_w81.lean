-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:01.249128+00:00
-- url     : https://prove2.me/submissions/60c727c0-6441-4be1-b933-38d801a1412f

import Definitions.hex_7b.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m5D8_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W81 = true := by decide +kernel
