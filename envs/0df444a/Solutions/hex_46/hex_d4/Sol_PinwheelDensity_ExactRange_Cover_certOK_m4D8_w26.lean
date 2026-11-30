-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:55.883999+00:00
-- url     : https://prove2.me/submissions/972cc3fa-5e00-46a0-9957-a2bde0f8b451

import Definitions.hex_3d.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4D8_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W26 = true := by decide +kernel
