-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.671262+00:00
-- url     : https://prove2.me/submissions/0f143f41-4d7c-4e1c-856a-6a3aceeed924

import Definitions.hex_5c.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W18 = true := by decide +kernel
