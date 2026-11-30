-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:40.902856+00:00
-- url     : https://prove2.me/submissions/36bb5a17-d287-4a2a-8fdc-c5e143bcd04f

import Definitions.hex_ae.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W11 = true := by decide +kernel
