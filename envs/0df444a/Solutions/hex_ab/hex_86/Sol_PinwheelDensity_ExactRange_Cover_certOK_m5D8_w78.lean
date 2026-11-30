-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:59:01.798758+00:00
-- url     : https://prove2.me/submissions/242ddae9-6397-4ed7-96d8-c5995ccb3cd6

import Definitions.hex_8c.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W78 = true := by decide +kernel
