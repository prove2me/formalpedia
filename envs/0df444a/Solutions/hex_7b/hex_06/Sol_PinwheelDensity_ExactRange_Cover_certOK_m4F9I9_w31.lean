-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.531771+00:00
-- url     : https://prove2.me/submissions/c10dfb6e-e81d-464e-9cc7-46fe3efefc6e

import Definitions.hex_76.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W31 = true := by decide +kernel
