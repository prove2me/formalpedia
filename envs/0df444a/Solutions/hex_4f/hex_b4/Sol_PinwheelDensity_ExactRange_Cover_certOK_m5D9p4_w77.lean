-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w77
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:21.031839+00:00
-- url     : https://prove2.me/submissions/49e93ef8-8573-4aeb-8301-d37413dc4480

import Definitions.hex_98.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w77

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W77 = true := by decide +kernel
