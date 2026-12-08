-- Prove2me | solution 2 for Csg.skirmishK_wet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:35:39.948485+00:00
-- url     : https://prove2.me/submissions/3217b77a-93e3-415c-b0bc-5e39d1eeaf43

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution (a1 : SoldierMove) (a2 : SniperMove) :
    skirmishCSG.K .wet a1 a2 = PMF.pure .wet := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
