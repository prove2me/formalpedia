-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:55.318567+00:00
-- url     : https://prove2.me/submissions/73615b83-7a95-4c0d-a434-ed653ea1f87f

import Definitions.hex_a4.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W7 = true := by decide +kernel
