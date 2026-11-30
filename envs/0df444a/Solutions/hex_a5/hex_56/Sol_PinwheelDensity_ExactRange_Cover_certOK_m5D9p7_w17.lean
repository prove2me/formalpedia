-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:55.712843+00:00
-- url     : https://prove2.me/submissions/3832f21d-c64a-40d0-8922-89a1ebf01d59

import Definitions.hex_39.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W17 = true := by decide +kernel
