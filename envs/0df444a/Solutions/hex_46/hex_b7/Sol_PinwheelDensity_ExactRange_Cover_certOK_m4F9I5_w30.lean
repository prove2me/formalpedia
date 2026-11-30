-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:27.988081+00:00
-- url     : https://prove2.me/submissions/35787e33-14d6-4add-ac56-4fb5a4f81ada

import Definitions.hex_05.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W30 = true := by decide +kernel
