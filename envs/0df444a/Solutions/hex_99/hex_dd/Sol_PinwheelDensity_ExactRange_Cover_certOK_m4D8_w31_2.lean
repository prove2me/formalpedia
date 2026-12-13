-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:33.598734+00:00
-- url     : https://prove2.me/submissions/aa8ea430-8862-4163-9d01-8c988e99aef4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ae.hex_ec.Def_PinwheelDensity_ExactRange_Cert_m4D8_w31
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W31 = true := by
  first | rfl | decide
