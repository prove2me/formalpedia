-- Prove2me | solution 2 for Csg.combine_hiderC_hider
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:58:51.798452+00:00
-- url     : https://prove2.me/submissions/84ef900a-406b-4209-8abd-ff20a38e83b9

import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
import Definitions.hex_8e.hex_6f.Def_Csg_Coalition
import Definitions.hex_d2.hex_77.Def_Csg_SkirmishFeintCoalition
set_option autoImplicit true
open Csg
theorem solution (aC : NCSG.CoalitionAction SkirmishAction hiderC)
    (aC' : NCSG.ComplementAction SkirmishAction hiderC) :
    NCSG.combine hiderC aC aC' SkirmishPlayer.hider = hiderSingletonEquiv aC := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
