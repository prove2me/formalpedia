-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.926706+00:00
-- url     : https://prove2.me/submissions/09a96b32-223c-462a-b352-2982ed367409

import Definitions.hex_be.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W32 = true := by decide +kernel
