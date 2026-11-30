-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:15.113452+00:00
-- url     : https://prove2.me/submissions/c797aaf4-b0e3-446b-a7a5-290b34aee290

import Definitions.hex_3e.hex_ab.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W15 = true := by decide +kernel
