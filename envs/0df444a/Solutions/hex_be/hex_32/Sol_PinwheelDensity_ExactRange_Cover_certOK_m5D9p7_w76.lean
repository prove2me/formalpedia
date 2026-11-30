-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.515517+00:00
-- url     : https://prove2.me/submissions/7c91f0f6-f039-41ce-90de-94a0b495de3b

import Definitions.hex_99.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W76 = true := by decide +kernel
