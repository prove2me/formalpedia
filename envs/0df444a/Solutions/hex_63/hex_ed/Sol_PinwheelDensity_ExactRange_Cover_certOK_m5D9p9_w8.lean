-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:25:34.505501+00:00
-- url     : https://prove2.me/submissions/3641a9e0-3c25-45e2-9a15-0d479f185b72

import Definitions.hex_c2.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W8 = true := by decide +kernel
