-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:56.807855+00:00
-- url     : https://prove2.me/submissions/bd35ce28-3e0f-48ac-9eec-6464193ec7ff

import Definitions.hex_a3.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W66 = true := by decide +kernel
