-- Prove2me | solution 3 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:50.342849+00:00
-- url     : https://prove2.me/submissions/747117f1-2d0a-41f1-8200-28aec952b52b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1a.hex_2c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w17
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W17 = true := by
  first | rfl | decide
