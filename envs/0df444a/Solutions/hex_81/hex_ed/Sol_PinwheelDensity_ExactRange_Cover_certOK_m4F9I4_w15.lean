-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:53.70314+00:00
-- url     : https://prove2.me/submissions/d23a2a50-0d24-4697-b863-300bad6a7c30

import Definitions.hex_e2.hex_97.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W15 = true := by decide +kernel
