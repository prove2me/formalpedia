-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:21.493954+00:00
-- url     : https://prove2.me/submissions/f161dec6-428a-4841-8c46-a60720c5919c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_1a.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4D9_w51
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W51 = true := by
  first | rfl | decide
