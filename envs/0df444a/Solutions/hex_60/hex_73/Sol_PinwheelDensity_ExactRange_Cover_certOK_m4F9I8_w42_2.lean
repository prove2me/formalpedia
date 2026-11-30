-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:07.695784+00:00
-- url     : https://prove2.me/submissions/ad819b42-ec16-4dab-bedb-d90daa44cd3a

import Definitions.hex_34.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W42 = true := by decide +kernel
