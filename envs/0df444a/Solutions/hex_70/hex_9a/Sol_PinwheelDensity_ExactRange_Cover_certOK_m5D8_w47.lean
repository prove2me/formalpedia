-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:46:23.725874+00:00
-- url     : https://prove2.me/submissions/75e53bfe-df3e-42c7-9776-6ad3e4ac3b8d

import Definitions.hex_bc.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m5D8_w47

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W47 = true := by decide +kernel
