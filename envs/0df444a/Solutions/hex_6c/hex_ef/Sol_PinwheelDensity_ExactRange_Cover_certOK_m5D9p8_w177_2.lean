-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w177
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:23.622344+00:00
-- url     : https://prove2.me/submissions/cafd5894-bf02-41fc-b6fc-345bc98ae8cc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_39.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w177
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W177 = true := by
  first | rfl | decide
