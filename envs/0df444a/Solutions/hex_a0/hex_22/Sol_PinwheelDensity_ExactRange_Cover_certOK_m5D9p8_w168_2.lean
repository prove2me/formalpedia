-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w168
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:23:24.174619+00:00
-- url     : https://prove2.me/submissions/451c4695-1691-4b98-94dc-20cabfbef797

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_bd.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w168
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p8W168 = true := by
  first | rfl | decide
