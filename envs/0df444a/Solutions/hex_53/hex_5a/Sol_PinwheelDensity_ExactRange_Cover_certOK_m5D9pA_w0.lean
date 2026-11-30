-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:38:47.545995+00:00
-- url     : https://prove2.me/submissions/4b3eee68-f6a1-4c5c-a760-0046acae1c66

import Definitions.hex_7e.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW0 = true := by decide +kernel
