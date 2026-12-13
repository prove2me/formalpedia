-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:42.396186+00:00
-- url     : https://prove2.me/submissions/956578ee-95d1-4563-b269-7284ebacfee1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_48.hex_68.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W0 = true := by
  first | rfl | decide
