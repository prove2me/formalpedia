-- Prove2me | solution 2 for Csg.skirmishK_hide_hide_wait
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:01.372909+00:00
-- url     : https://prove2.me/submissions/2457939f-e4f4-4500-856f-f1399a507580

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .hide .wait = PMF.pure .hide := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
