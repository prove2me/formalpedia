-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:39.995168+00:00
-- url     : https://prove2.me/submissions/85c3e8d6-0514-4bda-8419-a0e2e50e5d86

import Definitions.hex_93.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W9 = true := by decide +kernel
