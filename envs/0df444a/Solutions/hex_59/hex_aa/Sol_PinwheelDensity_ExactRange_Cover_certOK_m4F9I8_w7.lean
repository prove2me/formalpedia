-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.232673+00:00
-- url     : https://prove2.me/submissions/284b49a0-1d1c-4f2b-aea2-a385ef72e57c

import Definitions.hex_c5.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W7 = true := by decide +kernel
