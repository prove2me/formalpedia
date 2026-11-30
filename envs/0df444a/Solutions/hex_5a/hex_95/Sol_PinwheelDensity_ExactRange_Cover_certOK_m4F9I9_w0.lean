-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.024665+00:00
-- url     : https://prove2.me/submissions/514dfcbb-e39d-445c-a284-221426302a46

import Definitions.hex_ff.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W0 = true := by decide +kernel
