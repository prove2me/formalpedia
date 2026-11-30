-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.707607+00:00
-- url     : https://prove2.me/submissions/566b668f-7768-4303-9989-38b648ef28bd

import Definitions.hex_8d.hex_c2.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W44 = true := by decide +kernel
