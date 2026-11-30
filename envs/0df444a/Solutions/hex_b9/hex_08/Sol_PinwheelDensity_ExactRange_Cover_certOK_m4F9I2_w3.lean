-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:30:56.691526+00:00
-- url     : https://prove2.me/submissions/6e55dc4c-665b-4a31-b9dc-ce66b29cfb04

import Definitions.hex_56.hex_55.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W3 = true := by decide +kernel
