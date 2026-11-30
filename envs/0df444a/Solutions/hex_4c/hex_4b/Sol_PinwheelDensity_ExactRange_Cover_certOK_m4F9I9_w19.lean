-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:17:27.744512+00:00
-- url     : https://prove2.me/submissions/ec9bf8cc-c457-4ef5-9952-2d2f4a02963f

import Definitions.hex_26.hex_05.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W19 = true := by decide +kernel
