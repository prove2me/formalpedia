-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:37.839943+00:00
-- url     : https://prove2.me/submissions/42839547-a256-40b6-9fdc-34de819af65c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c4.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w1
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W1 = true := by
  first | rfl | decide
