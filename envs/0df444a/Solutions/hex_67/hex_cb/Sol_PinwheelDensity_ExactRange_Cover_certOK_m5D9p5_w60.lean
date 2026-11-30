-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:20.005862+00:00
-- url     : https://prove2.me/submissions/65079790-24b0-45bf-8728-278739b7d370

import Definitions.hex_86.hex_91.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5W60 = true := by decide +kernel
