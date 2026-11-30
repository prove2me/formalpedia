-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w162
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.539538+00:00
-- url     : https://prove2.me/submissions/93ac1a78-778e-4eea-bfd3-e19400f5bea0

import Definitions.hex_1a.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w162

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W162 = true := by decide +kernel
