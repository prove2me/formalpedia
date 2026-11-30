-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:00.200986+00:00
-- url     : https://prove2.me/submissions/ecbc5aa1-c9a3-4c82-be62-1798374ba117

import Definitions.hex_dd.hex_12.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W29 = true := by decide +kernel
