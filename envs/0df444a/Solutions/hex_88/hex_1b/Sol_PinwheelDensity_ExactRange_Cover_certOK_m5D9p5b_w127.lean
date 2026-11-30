-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w127
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.32105+00:00
-- url     : https://prove2.me/submissions/51f7fd59-20c5-4e37-88e8-2ef496ca21aa

import Definitions.hex_af.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w127

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW127 = true := by decide +kernel
