-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w179
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:25.099046+00:00
-- url     : https://prove2.me/submissions/447fc115-5804-45c0-b415-398bfda95fff

import Definitions.hex_fb.hex_76.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w179

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W179 = true := by decide +kernel
