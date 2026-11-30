-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:40.966545+00:00
-- url     : https://prove2.me/submissions/82717079-39d4-40ec-b18d-52e2d6be1a4a

import Definitions.hex_c5.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W13 = true := by decide +kernel
