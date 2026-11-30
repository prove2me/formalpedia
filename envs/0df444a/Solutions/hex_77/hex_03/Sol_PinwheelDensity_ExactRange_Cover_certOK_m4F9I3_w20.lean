-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:09:55.052132+00:00
-- url     : https://prove2.me/submissions/a66550c6-9dc8-42ce-b369-229c3002efc7

import Definitions.hex_7e.hex_b2.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3W20 = true := by decide +kernel
