-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.059224+00:00
-- url     : https://prove2.me/submissions/081ee3ae-c637-4f8c-9796-f07dc6c0ce9c

import Definitions.hex_47.hex_56.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW30 = true := by decide +kernel
