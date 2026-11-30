-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:34.150131+00:00
-- url     : https://prove2.me/submissions/94f586b3-ce44-44ae-9d66-cc8df8391679

import Definitions.hex_f9.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W86 = true := by decide +kernel
