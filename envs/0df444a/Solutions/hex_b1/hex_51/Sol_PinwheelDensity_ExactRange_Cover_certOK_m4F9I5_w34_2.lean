-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w34
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:36.185314+00:00
-- url     : https://prove2.me/submissions/10d4fd7a-bd30-4147-a720-89916c2c65a5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f0.hex_46.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w34
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I5W34 = true := by
  first | rfl | decide
