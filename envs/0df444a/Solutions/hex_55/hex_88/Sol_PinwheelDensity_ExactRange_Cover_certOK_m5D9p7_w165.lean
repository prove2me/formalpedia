-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w165
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.761063+00:00
-- url     : https://prove2.me/submissions/e6b27e5f-1696-48b7-aa15-6f5d3e60630c

import Definitions.hex_fd.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w165

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W165 = true := by decide +kernel
