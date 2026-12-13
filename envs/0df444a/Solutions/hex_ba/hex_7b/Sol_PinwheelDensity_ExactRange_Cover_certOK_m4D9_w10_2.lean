-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:24.044264+00:00
-- url     : https://prove2.me/submissions/2cc1b2ae-0499-44a0-829c-112cd1c41a6b

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_41.hex_52.Def_PinwheelDensity_ExactRange_Cert_m4D9_w10
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W10 = true := by
  first | rfl | decide
