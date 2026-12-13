-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:22.297899+00:00
-- url     : https://prove2.me/submissions/586583b0-a3d2-410c-9953-62acc9a69181

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_67.hex_29.Def_PinwheelDensity_ExactRange_Cert_m4D9_w17
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W17 = true := by
  first | rfl | decide
