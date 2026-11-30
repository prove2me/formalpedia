-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:22.560763+00:00
-- url     : https://prove2.me/submissions/fcb6f5dd-2cae-4316-aaa4-49fa24c6da83

import Definitions.hex_52.hex_33.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W32 = true := by decide +kernel
