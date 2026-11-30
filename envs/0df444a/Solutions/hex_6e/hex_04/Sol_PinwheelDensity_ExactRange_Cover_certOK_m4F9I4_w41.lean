-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:06.188165+00:00
-- url     : https://prove2.me/submissions/7b087ee8-625f-4294-9f3c-5d6eb261382e

import Definitions.hex_3f.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W41 = true := by decide +kernel
