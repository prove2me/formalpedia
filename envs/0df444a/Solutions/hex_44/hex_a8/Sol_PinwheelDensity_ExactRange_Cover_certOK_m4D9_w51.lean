-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:33:52.696129+00:00
-- url     : https://prove2.me/submissions/a1225fbc-8416-4f55-851c-b3cdc2b5de03

import Definitions.hex_1a.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4D9_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W51 = true := by decide +kernel
