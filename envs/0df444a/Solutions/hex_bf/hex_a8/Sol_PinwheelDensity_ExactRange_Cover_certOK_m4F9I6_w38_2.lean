-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:35.731573+00:00
-- url     : https://prove2.me/submissions/5ad4b05d-a5aa-499d-b15b-1be394dd65b0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5a.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w38
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I6W38 = true := by
  first | rfl | decide
