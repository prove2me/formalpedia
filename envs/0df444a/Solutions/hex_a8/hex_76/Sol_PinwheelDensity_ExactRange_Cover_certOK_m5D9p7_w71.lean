-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.450773+00:00
-- url     : https://prove2.me/submissions/972c6172-ee1c-413d-be4a-2d396260bc33

import Definitions.hex_52.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W71 = true := by decide +kernel
