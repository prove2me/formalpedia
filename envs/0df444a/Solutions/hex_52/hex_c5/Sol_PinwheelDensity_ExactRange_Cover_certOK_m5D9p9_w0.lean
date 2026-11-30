-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:35.612239+00:00
-- url     : https://prove2.me/submissions/ef3ef671-0fc9-40c7-b4e9-473dddcd594d

import Definitions.hex_48.hex_68.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W0 = true := by decide +kernel
