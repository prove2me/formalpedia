-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:45.068455+00:00
-- url     : https://prove2.me/submissions/a7998ac2-9bbd-4586-9940-8846664663a8

import Definitions.hex_db.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W18 = true := by decide +kernel
