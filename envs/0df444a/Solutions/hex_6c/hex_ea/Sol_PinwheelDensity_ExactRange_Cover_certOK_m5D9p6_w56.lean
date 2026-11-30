-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:43.011958+00:00
-- url     : https://prove2.me/submissions/abd92fd7-5abd-447c-962e-2b32c3d305f3

import Definitions.hex_07.hex_04.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w56

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W56 = true := by decide +kernel
