-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.12173+00:00
-- url     : https://prove2.me/submissions/7448c7fa-2e7a-4856-8033-9fcdb5655039

import Definitions.hex_4a.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W12 = true := by decide +kernel
