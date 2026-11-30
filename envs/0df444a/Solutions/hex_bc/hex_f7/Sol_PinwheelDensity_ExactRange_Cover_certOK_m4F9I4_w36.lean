-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.122293+00:00
-- url     : https://prove2.me/submissions/98ce6a5d-4008-48c5-9a12-158daa7f0998

import Definitions.hex_9a.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W36 = true := by decide +kernel
