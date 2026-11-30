-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.246846+00:00
-- url     : https://prove2.me/submissions/979c7b3b-eabd-4c8f-ab61-f7ea579a0f07

import Definitions.hex_a6.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W88 = true := by decide +kernel
