-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w98
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.669034+00:00
-- url     : https://prove2.me/submissions/006f7ece-0796-4557-9131-533082b41bc8

import Definitions.hex_65.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w98

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW98 = true := by decide +kernel
