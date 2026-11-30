-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w182
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:46:28.364786+00:00
-- url     : https://prove2.me/submissions/81c995ea-b86b-4530-9662-48462ce63e6e

import Definitions.hex_06.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w182

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W182 = true := by decide +kernel
