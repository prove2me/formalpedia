-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.564138+00:00
-- url     : https://prove2.me/submissions/ca4e5f6f-881e-4bf0-a480-407461e1cbbc

import Definitions.hex_bc.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W40 = true := by decide +kernel
