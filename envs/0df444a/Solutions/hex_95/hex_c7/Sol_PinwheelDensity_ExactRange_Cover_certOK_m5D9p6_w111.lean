-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w111
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.172572+00:00
-- url     : https://prove2.me/submissions/f60e5646-7c1a-42b2-a687-c3675a629a7c

import Definitions.hex_b7.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w111

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W111 = true := by decide +kernel
