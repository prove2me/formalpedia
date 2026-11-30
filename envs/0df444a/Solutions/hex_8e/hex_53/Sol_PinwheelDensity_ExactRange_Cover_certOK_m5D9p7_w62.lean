-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.541004+00:00
-- url     : https://prove2.me/submissions/05f26fac-76d5-4f23-abe2-bf2aba6919e0

import Definitions.hex_9b.hex_24.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W62 = true := by decide +kernel
