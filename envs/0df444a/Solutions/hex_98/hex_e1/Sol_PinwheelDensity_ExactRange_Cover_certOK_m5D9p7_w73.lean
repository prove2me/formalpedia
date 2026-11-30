-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.983138+00:00
-- url     : https://prove2.me/submissions/b2455885-eb7b-4915-b2a5-debf2a09988c

import Definitions.hex_af.hex_90.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W73 = true := by decide +kernel
