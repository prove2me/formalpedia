-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.13705+00:00
-- url     : https://prove2.me/submissions/e8249021-dd21-4535-bd8e-e4e3194ed0cc

import Definitions.hex_1b.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W36 = true := by decide +kernel
