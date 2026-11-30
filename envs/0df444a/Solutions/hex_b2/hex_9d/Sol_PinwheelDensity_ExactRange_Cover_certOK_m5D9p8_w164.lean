-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w164
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:01.733923+00:00
-- url     : https://prove2.me/submissions/8200f112-7f5e-4b5f-9207-e549525732bd

import Definitions.hex_9b.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w164

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W164 = true := by decide +kernel
