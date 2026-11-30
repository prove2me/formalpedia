-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.374218+00:00
-- url     : https://prove2.me/submissions/0e705130-a230-4a70-b033-142b5360cd5d

import Definitions.hex_5c.hex_c8.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W9 = true := by decide +kernel
