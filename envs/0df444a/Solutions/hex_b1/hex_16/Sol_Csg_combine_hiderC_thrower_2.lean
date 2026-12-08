-- Prove2me | solution 2 for Csg.combine_hiderC_thrower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:04:48.157129+00:00
-- url     : https://prove2.me/submissions/d98df40e-891f-4dbe-addc-9e07763d3b5f

import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
import Definitions.hex_8e.hex_6f.Def_Csg_Coalition
import Definitions.hex_d2.hex_77.Def_Csg_SkirmishFeintCoalition
set_option autoImplicit true
open Csg
theorem solution (aC : NCSG.CoalitionAction SkirmishAction hiderC)
    (aC' : NCSG.ComplementAction SkirmishAction hiderC) :
    NCSG.combine hiderC aC aC' SkirmishPlayer.thrower = throwerComplementEquiv aC' := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
