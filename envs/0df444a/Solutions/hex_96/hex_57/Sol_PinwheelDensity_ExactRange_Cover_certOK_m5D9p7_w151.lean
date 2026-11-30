-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w151
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.213148+00:00
-- url     : https://prove2.me/submissions/5685fe2d-f250-4ed4-bcc8-e74f66be4bc3

import Definitions.hex_65.hex_77.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w151

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W151 = true := by decide +kernel
