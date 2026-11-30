-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.064037+00:00
-- url     : https://prove2.me/submissions/f2729113-ffdd-4181-aa2c-1970ad71c7fb

import Definitions.hex_79.hex_5d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W40 = true := by decide +kernel
