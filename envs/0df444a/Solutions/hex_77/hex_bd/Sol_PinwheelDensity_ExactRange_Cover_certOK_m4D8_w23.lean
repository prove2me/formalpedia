-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:18.144288+00:00
-- url     : https://prove2.me/submissions/0fc7e8ba-d296-4d1e-b020-dd51a9f9b624

import Definitions.hex_99.hex_db.Def_PinwheelDensity_ExactRange_Cert_m4D8_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W23 = true := by decide +kernel
