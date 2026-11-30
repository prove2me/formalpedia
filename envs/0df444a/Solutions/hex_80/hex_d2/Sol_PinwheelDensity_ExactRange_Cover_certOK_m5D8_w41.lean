-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:30:15.597521+00:00
-- url     : https://prove2.me/submissions/27af324b-748e-4434-aab0-8c9c0911ade8

import Definitions.hex_92.hex_84.Def_PinwheelDensity_ExactRange_Cert_m5D8_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W41 = true := by decide +kernel
