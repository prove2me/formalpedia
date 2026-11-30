-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.923131+00:00
-- url     : https://prove2.me/submissions/08df6fb3-c964-4349-8a28-44288b6833d8

import Definitions.hex_cf.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4D9_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W35 = true := by decide +kernel
