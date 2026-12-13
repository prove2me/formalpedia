-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:52.464462+00:00
-- url     : https://prove2.me/submissions/e05db6dd-c3b9-4ce8-ba84-40b6c2a05732

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_84.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w51
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5W51 = true := by
  first | rfl | decide
