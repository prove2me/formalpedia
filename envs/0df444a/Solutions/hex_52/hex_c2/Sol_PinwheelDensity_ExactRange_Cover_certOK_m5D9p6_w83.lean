-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:00.452132+00:00
-- url     : https://prove2.me/submissions/d33b4adb-eaa6-4326-bba8-6b4b37799974

import Definitions.hex_d8.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W83 = true := by decide +kernel
