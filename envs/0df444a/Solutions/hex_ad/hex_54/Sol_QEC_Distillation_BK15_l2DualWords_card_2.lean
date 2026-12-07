-- Prove2me | solution 2 for QEC.Distillation.BK15.l2DualWords_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:37.694596+00:00
-- url     : https://prove2.me/submissions/2447cdfc-f087-4b2e-91b2-379284fd7c78

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution : l2DualWords.card = 32 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
