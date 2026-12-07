-- Prove2me | solution 2 for ULHC.sidesIn_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:31.546958+00:00
-- url     : https://prove2.me/submissions/ab1ffe0a-3732-4e8d-acde-a94fc61fbf0f

import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_50.hex_78.Def_ULHC_Dual
set_option autoImplicit true
open ULHC
open Finset Classical
theorem solution (c : Pt) : sidesIn ∅ c = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
