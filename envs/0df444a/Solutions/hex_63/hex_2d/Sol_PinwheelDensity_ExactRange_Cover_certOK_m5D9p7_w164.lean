-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w164
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:45.678552+00:00
-- url     : https://prove2.me/submissions/23db5bc6-c1dc-4474-83d0-2832a151fb17

import Definitions.hex_bd.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w164

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W164 = true := by decide +kernel
