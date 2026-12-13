-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:52.45242+00:00
-- url     : https://prove2.me/submissions/c80cc893-323f-49f0-9e54-80adcb908634

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c5.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w31
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W31 = true := by
  first | rfl | decide
