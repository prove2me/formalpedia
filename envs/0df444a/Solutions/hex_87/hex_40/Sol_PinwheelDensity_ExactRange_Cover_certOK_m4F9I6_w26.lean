-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:06.965155+00:00
-- url     : https://prove2.me/submissions/896b6b9c-5c96-4a35-ae33-ec7c64037a9f

import Definitions.hex_92.hex_94.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W26 = true := by decide +kernel
