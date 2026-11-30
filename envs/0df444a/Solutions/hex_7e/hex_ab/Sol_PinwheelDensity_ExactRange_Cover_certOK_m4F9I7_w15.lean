-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.377348+00:00
-- url     : https://prove2.me/submissions/0939aed1-57c7-4905-996a-db2e0bf7238f

import Definitions.hex_0f.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W15 = true := by decide +kernel
