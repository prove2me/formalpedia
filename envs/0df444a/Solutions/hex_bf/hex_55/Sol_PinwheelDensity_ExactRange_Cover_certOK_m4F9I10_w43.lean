-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:03.198131+00:00
-- url     : https://prove2.me/submissions/d9d74302-d03b-46c2-ae2d-6f9a70440bfd

import Definitions.hex_f4.hex_54.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W43 = true := by decide +kernel
