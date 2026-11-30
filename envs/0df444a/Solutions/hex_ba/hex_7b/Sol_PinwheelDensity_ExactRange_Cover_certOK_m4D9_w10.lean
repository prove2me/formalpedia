-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:08:56.017342+00:00
-- url     : https://prove2.me/submissions/1fb07b39-541e-467d-a18d-3c4a4ec6d759

import Definitions.hex_41.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4D9_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W10 = true := by decide +kernel
