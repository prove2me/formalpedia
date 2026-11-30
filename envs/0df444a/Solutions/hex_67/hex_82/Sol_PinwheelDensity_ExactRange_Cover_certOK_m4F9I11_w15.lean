-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.170929+00:00
-- url     : https://prove2.me/submissions/2235fefc-f079-4068-a4d7-dc022db4e6e9

import Definitions.hex_49.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W15 = true := by decide +kernel
