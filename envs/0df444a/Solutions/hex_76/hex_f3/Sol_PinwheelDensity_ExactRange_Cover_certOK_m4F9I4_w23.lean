-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.558472+00:00
-- url     : https://prove2.me/submissions/5d2a1947-2c52-4ce9-aa45-937052f0d1f7

import Definitions.hex_87.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W23 = true := by decide +kernel
