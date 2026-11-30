-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:40.517164+00:00
-- url     : https://prove2.me/submissions/63540629-0a01-4416-ba00-90134104f908

import Definitions.hex_13.hex_56.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW24 = true := by decide +kernel
