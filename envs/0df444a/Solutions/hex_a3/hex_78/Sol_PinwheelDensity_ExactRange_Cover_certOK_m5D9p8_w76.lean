-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.872535+00:00
-- url     : https://prove2.me/submissions/c3e0148e-9667-4c25-aae7-f283ccff7248

import Definitions.hex_4a.hex_45.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W76 = true := by decide +kernel
