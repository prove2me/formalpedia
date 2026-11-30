-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:38.713368+00:00
-- url     : https://prove2.me/submissions/9ff22742-0b1b-4fe8-9dbf-d85b81e28efb

import Definitions.hex_81.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W11 = true := by decide +kernel
