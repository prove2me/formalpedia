-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:39.945559+00:00
-- url     : https://prove2.me/submissions/30fdd16b-ac5a-435b-b873-f7100e97a499

import Definitions.hex_d1.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D8_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W20 = true := by decide +kernel
