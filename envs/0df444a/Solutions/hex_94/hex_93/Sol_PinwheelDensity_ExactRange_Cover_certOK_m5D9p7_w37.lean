-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.979067+00:00
-- url     : https://prove2.me/submissions/9c8cedbb-9652-4c20-aaff-e381ffef8a8e

import Definitions.hex_a9.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W37 = true := by decide +kernel
