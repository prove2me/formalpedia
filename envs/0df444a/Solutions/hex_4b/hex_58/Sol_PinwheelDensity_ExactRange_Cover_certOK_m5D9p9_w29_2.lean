-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:15:43.528644+00:00
-- url     : https://prove2.me/submissions/a526863f-b5ea-4c1a-82e8-e802f52036ef

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_dd.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w29
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W29 = true := by
  first | rfl | decide
