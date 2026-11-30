-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w144
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.714111+00:00
-- url     : https://prove2.me/submissions/13d72ee2-010d-4ea0-ac3f-54315e723ba0

import Definitions.hex_c2.hex_16.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w144

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W144 = true := by decide +kernel
