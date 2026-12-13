-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w48
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:34.7212+00:00
-- url     : https://prove2.me/submissions/221a0455-cde2-44ea-9778-25a1c8f59f0a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_af.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4D8_w48
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D8W48 = true := by
  first | rfl | decide
