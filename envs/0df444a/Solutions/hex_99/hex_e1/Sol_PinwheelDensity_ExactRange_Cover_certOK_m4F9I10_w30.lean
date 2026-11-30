-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:53.577451+00:00
-- url     : https://prove2.me/submissions/cbf9ae28-06d5-4a63-a3ff-bad559b15be4

import Definitions.hex_28.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W30 = true := by decide +kernel
