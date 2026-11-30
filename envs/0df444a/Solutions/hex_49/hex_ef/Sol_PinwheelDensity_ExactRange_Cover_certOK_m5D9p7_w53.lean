-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.427602+00:00
-- url     : https://prove2.me/submissions/b2d1d35b-b506-4004-8ca5-b95a9bc3dcae

import Definitions.hex_06.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W53 = true := by decide +kernel
