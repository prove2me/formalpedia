-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.460505+00:00
-- url     : https://prove2.me/submissions/5944720c-9dc3-4c99-8a93-e066e7075437

import Definitions.hex_ea.hex_72.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W22 = true := by decide +kernel
