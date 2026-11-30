-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:07:54.559944+00:00
-- url     : https://prove2.me/submissions/b0e71a88-8325-42cc-a8dd-85bb2a8e6905

import Definitions.hex_e0.hex_65.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3W0 = true := by decide +kernel
