-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:02.914101+00:00
-- url     : https://prove2.me/submissions/b26361ac-0a51-403c-9972-1a1931caa52f

import Definitions.hex_e4.hex_bc.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W13 = true := by decide +kernel
