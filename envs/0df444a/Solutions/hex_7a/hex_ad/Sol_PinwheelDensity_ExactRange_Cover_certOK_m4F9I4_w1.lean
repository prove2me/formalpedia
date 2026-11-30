-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.296913+00:00
-- url     : https://prove2.me/submissions/5ec2f7a2-18ae-464a-9b14-e0dc301b29e6

import Definitions.hex_c4.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W1 = true := by decide +kernel
