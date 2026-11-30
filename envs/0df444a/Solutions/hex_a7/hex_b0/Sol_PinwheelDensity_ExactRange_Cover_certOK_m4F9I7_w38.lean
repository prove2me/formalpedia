-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:16.49157+00:00
-- url     : https://prove2.me/submissions/baba0374-e263-4f12-abe7-0cc4835f8e1e

import Definitions.hex_e2.hex_ee.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W38 = true := by decide +kernel
