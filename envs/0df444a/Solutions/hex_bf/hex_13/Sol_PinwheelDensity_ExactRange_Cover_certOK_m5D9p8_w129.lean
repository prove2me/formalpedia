-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w129
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:27.985189+00:00
-- url     : https://prove2.me/submissions/5f3c4523-6728-43bb-9c9a-891202460def

import Definitions.hex_0d.hex_93.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w129

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W129 = true := by decide +kernel
