-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w127
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:49.369162+00:00
-- url     : https://prove2.me/submissions/475c5e6a-58f5-494b-9373-486314d656a7

import Definitions.hex_40.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w127

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W127 = true := by decide +kernel
