-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:12:11.98393+00:00
-- url     : https://prove2.me/submissions/5e3d9b7b-7aaa-4fef-86db-6dceb476fe1e

import Definitions.hex_35.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W33 = true := by decide +kernel
