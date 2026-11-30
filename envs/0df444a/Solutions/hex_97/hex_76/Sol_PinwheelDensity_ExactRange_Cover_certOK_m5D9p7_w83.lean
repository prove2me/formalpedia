-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.980511+00:00
-- url     : https://prove2.me/submissions/949c7e48-af0d-4964-a8a4-b2b8f36577b2

import Definitions.hex_f2.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W83 = true := by decide +kernel
