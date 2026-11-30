-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:07.647279+00:00
-- url     : https://prove2.me/submissions/781f992a-a4b8-4558-ba5b-ac0b81841273

import Definitions.hex_50.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W3 = true := by decide +kernel
