-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:14.679134+00:00
-- url     : https://prove2.me/submissions/d1470ce6-6c1c-48fa-998e-81a9e52356a7

import Definitions.hex_ae.hex_80.Def_PinwheelDensity_ExactRange_Cert_m4D9_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W33 = true := by decide +kernel
