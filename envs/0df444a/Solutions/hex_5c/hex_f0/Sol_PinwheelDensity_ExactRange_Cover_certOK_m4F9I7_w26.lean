-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:21.268528+00:00
-- url     : https://prove2.me/submissions/7fe4b28e-2bb6-4c39-b8e9-e8c217160d2c

import Definitions.hex_a8.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W26 = true := by decide +kernel
