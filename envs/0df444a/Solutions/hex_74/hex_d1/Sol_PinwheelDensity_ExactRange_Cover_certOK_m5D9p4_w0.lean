-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:14:42.874745+00:00
-- url     : https://prove2.me/submissions/9296647c-4a99-4f50-a53e-a958e232221a

import Definitions.hex_19.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W0 = true := by decide +kernel
