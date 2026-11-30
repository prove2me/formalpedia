-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w170
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.661927+00:00
-- url     : https://prove2.me/submissions/18b95640-2523-426f-8a79-2972e9839e58

import Definitions.hex_8a.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w170

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W170 = true := by decide +kernel
