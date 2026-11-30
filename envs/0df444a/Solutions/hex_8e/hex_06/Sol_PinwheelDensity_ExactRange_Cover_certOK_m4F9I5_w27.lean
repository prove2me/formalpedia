-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.004289+00:00
-- url     : https://prove2.me/submissions/0aa89651-cdb4-4cf9-94d3-cee560dd0dcc

import Definitions.hex_c3.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W27 = true := by decide +kernel
