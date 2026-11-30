-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:52.219802+00:00
-- url     : https://prove2.me/submissions/1a9f6cd7-5e35-4413-a5b1-9a97b2a70800

import Definitions.hex_0f.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W11 = true := by decide +kernel
