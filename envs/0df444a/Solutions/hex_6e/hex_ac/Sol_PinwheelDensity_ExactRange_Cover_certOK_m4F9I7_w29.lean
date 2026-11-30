-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:05.966376+00:00
-- url     : https://prove2.me/submissions/8b498b3e-e9e1-4010-a86e-ad4b94b82caa

import Definitions.hex_e9.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W29 = true := by decide +kernel
