-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:49.533232+00:00
-- url     : https://prove2.me/submissions/b663407f-2f58-4c16-84eb-3f9bde62d2a2

import Definitions.hex_c5.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W34 = true := by decide +kernel
