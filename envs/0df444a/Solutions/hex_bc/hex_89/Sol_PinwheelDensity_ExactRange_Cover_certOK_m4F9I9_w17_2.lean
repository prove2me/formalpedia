-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:54:35.183134+00:00
-- url     : https://prove2.me/submissions/bd7b7b54-daa1-4ea4-824c-c170753d6a52

import Definitions.hex_1a.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W17 = true := by decide +kernel
