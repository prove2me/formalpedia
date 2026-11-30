-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.058822+00:00
-- url     : https://prove2.me/submissions/f70fd187-0557-443d-96c9-332c40b41200

import Definitions.hex_a2.hex_82.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W26 = true := by decide +kernel
