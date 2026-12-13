-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:26:10.675389+00:00
-- url     : https://prove2.me/submissions/3671b930-09ea-47df-b6e8-2d4fbe8a22cc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_df.hex_6b.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w20
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I10W20 = true := by
  first | rfl | decide
