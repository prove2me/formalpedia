-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.686834+00:00
-- url     : https://prove2.me/submissions/46e8eafe-823f-48e4-9fe1-9069b396680b

import Definitions.hex_f1.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W46 = true := by decide +kernel
