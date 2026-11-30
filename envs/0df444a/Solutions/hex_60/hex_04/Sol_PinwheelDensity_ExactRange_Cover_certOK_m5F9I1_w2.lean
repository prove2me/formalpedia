-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:29:16.885361+00:00
-- url     : https://prove2.me/submissions/9b5489e1-1c4d-4514-8656-bc7e439c97ba

import Definitions.hex_78.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5F9I1W2 = true := by decide +kernel
