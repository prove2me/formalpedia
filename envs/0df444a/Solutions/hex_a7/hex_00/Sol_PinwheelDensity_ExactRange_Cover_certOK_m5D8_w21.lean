-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:34.293179+00:00
-- url     : https://prove2.me/submissions/fb4158c3-ac77-4ebe-805e-96a8941aad39

import Definitions.hex_2e.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W21 = true := by decide +kernel
