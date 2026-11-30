-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:33.339676+00:00
-- url     : https://prove2.me/submissions/bf5296fe-d56f-48ee-b547-c7915ef5e6b7

import Definitions.hex_31.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W8 = true := by decide +kernel
