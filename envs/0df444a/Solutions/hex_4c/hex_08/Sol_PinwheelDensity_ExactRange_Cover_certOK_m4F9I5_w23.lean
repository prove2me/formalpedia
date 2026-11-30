-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:38.935225+00:00
-- url     : https://prove2.me/submissions/b390f401-33e6-4afd-88c6-ee6ecaccd55d

import Definitions.hex_30.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W23 = true := by decide +kernel
