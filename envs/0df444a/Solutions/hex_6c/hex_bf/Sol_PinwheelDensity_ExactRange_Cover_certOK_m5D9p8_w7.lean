-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.048166+00:00
-- url     : https://prove2.me/submissions/3c47b928-e304-4d00-960b-96ac79b60ee4

import Definitions.hex_92.hex_b1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W7 = true := by decide +kernel
