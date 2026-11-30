-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w109
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.519279+00:00
-- url     : https://prove2.me/submissions/dce04762-cce2-41e2-9953-5c6a8c582ad8

import Definitions.hex_66.hex_db.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w109

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W109 = true := by decide +kernel
