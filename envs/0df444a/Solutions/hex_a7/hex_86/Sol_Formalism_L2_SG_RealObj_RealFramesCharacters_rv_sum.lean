-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.RealFramesCharacters.rv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:39.127509+00:00
-- url     : https://prove2.me/submissions/d3a6725f-5974-43e3-ae7e-253676ec6653

import Mathlib
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormRegularity
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_14.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealFramesCharacters
import Theorems.hex_14.hex_61.Thm_Formalism_L2_SG_Pf_Level_rvHom_apply
import Theorems.hex_aa.hex_10.Thm_Formalism_L2_SG_Pf_Vanish2_rvHom_apply
import Theorems.hex_38.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RealFramesCharacters
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.RealFramesCharacters
theorem _root_.solution (v : InfinitePlace X.B.I.F) {ι : Type} (t : Finset ι) (c : ι → X.B.I.E) (y : ι → Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (∑ i ∈ t, c i • y i) = ∑ i ∈ t, X.B.I.φ v (c i) • rv X.B.I v (y i) := by
  rw [← Formalism.L2.SG.Pf.Vanish2.rvHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Formalism.L2.SG.Pf.Vanish2.rv_smul']
  rfl
end Formalism.L2.SG.RealObj.RealFramesCharacters
