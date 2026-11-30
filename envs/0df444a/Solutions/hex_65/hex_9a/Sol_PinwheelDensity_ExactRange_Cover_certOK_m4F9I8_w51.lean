-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.776363+00:00
-- url     : https://prove2.me/submissions/0653bb2a-7c7d-45dd-b84e-98c639d69da8

import Definitions.hex_5b.hex_25.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W51 = true := by decide +kernel
