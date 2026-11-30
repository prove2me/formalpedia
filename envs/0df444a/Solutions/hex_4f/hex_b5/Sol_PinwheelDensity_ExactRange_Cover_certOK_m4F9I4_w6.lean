-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.118181+00:00
-- url     : https://prove2.me/submissions/1c02c8fc-af27-4e34-ad33-c28820d02f89

import Definitions.hex_ee.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W6 = true := by decide +kernel
