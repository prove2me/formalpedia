-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.82736+00:00
-- url     : https://prove2.me/submissions/a38c3df4-5f7e-4c1e-90f2-fcb3f62f93cb

import Definitions.hex_2e.hex_e8.Def_PinwheelDensity_ExactRange_Cert_m4D9_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W28 = true := by decide +kernel
