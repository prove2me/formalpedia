-- Prove2me | solution 2 for Csg.skirmishK_hide_hide_throw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:05.065499+00:00
-- url     : https://prove2.me/submissions/5a3b2b81-046e-49e3-93ee-631c312fc0c1

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
set_option autoImplicit true
open Csg
theorem solution : skirmishCSG.K .hide .hide .throw = PMF.pure .home := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
