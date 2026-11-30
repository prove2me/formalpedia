-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:09.865612+00:00
-- url     : https://prove2.me/submissions/4e038a10-eff9-484a-bc70-7e7dcee7d7ea

import Definitions.hex_66.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W50 = true := by decide +kernel
