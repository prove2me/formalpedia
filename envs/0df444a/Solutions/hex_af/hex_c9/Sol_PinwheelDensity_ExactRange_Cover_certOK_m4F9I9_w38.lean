-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:18:18.187742+00:00
-- url     : https://prove2.me/submissions/93f3b08e-fa67-401c-8956-c9c8808a61e1

import Definitions.hex_5d.hex_58.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W38 = true := by decide +kernel
