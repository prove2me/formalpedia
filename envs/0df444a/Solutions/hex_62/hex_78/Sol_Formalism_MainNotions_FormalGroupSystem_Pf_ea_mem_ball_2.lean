-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:23.266972+00:00
-- url     : https://prove2.me/submissions/d0be7c12-76c4-4af5-9dac-5b3c9d4b1e87

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
theorem solution {K' : Type} [NormedField K'] [IsUltrametricDist K'] {x : K'} : x ∈ ea_ball K' ↔ ‖x‖ ≤ 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
