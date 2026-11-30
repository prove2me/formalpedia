-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.321768+00:00
-- url     : https://prove2.me/submissions/8d505f83-fd26-4b49-b019-6a2473650732

import Definitions.hex_41.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W70 = true := by decide +kernel
