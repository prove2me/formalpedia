-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:42.087999+00:00
-- url     : https://prove2.me/submissions/bc6ab6b7-1ddc-4005-8686-f4ea324948dd

import Definitions.hex_51.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W2 = true := by decide +kernel
