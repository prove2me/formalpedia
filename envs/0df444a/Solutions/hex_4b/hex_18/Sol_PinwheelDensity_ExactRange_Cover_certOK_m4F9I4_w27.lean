-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:26.313108+00:00
-- url     : https://prove2.me/submissions/62c964ac-c5e4-43e2-9eac-994ce048e182

import Definitions.hex_7b.hex_03.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W27 = true := by decide +kernel
