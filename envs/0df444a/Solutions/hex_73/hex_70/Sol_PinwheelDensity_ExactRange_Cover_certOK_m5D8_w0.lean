-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:47:55.855077+00:00
-- url     : https://prove2.me/submissions/b3ffb1f4-7834-443a-bcfc-3ffbce408bee

import Definitions.hex_0f.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D8_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W0 = true := by decide +kernel
