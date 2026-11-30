-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w112
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:28.470867+00:00
-- url     : https://prove2.me/submissions/df92b0d1-0245-48b1-b012-0a0b7271d419

import Definitions.hex_68.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w112

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W112 = true := by decide +kernel
