-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:30:24.343349+00:00
-- url     : https://prove2.me/submissions/a9d2571c-8814-4c64-bb7e-28094db91b4d

import Definitions.hex_41.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W70 = true := by decide +kernel
