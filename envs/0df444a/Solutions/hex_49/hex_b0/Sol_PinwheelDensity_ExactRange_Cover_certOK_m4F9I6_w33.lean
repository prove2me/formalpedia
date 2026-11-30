-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.591668+00:00
-- url     : https://prove2.me/submissions/06bde6f1-8aaa-49aa-96dc-da3e85dc27f3

import Definitions.hex_c4.hex_0c.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W33 = true := by decide +kernel
