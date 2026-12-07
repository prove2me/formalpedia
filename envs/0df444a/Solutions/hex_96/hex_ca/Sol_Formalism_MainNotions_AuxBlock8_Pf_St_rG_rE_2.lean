-- Prove2me | solution 2 for Formalism.MainNotions.AuxBlock8.Pf.St.rG_rE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:57.752507+00:00
-- url     : https://prove2.me/submissions/016e0b46-432a-4783-ab3f-9e1fdf4734cf

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
theorem solution (s : Scale) : rG s = rE s.eps := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
