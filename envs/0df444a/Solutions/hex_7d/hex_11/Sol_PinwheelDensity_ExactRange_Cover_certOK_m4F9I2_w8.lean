-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:52.227575+00:00
-- url     : https://prove2.me/submissions/bd5fc264-a2b2-42b6-ab9d-66f40012d58a

import Definitions.hex_95.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W8 = true := by decide +kernel
