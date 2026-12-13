-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:25.400879+00:00
-- url     : https://prove2.me/submissions/ee31da1c-219d-40bc-aff3-7f65784f4db8

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e9.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w23
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I3bW23 = true := by
  first | rfl | decide
