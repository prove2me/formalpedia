-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.070026+00:00
-- url     : https://prove2.me/submissions/aedd9435-decd-4c6f-9deb-b7188e7b2277

import Definitions.hex_33.hex_fd.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W53 = true := by decide +kernel
