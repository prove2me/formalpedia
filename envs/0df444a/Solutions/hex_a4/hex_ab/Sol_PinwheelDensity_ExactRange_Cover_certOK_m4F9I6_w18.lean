-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:00.262563+00:00
-- url     : https://prove2.me/submissions/3ed713fa-f713-4b5f-9fa0-6d1e92d4c286

import Definitions.hex_26.hex_86.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W18 = true := by decide +kernel
