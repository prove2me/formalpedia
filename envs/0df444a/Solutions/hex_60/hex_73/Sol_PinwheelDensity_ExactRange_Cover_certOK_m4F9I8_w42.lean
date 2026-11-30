-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:29.251138+00:00
-- url     : https://prove2.me/submissions/e96dbe62-8dbb-49e2-97c9-4661bb0d2748

import Definitions.hex_34.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W42 = true := by decide +kernel
