-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:05.526865+00:00
-- url     : https://prove2.me/submissions/d00dd820-4f31-42b5-bf63-00d279c74903

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_3f.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w41
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I4W41 = true := by
  first | rfl | decide
