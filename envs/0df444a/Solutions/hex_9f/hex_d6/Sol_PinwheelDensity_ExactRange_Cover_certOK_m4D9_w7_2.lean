-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:13.142622+00:00
-- url     : https://prove2.me/submissions/2869e473-1eaa-43c5-a620-cac726c62ffb

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_8b.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4D9_w7
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W7 = true := by
  first | rfl | decide
