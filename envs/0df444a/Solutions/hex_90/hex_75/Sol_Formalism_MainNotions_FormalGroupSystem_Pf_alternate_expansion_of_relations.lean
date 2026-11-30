-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.alternate_expansion_of_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:52.36414+00:00
-- url     : https://prove2.me/submissions/0c89fb03-c6e9-48d0-9c16-57c9dd0e583f

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Theorems.hex_68.hex_03.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ci
import Theorems.hex_80.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cii
import Theorems.hex_ca.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ciii
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_c2.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_mHat
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hH : RestHecke X) (hT : RestTmFQ X) (h3b : adm3b D X) (h3 : PointsLemma D X)
    (h2b : MassRatio₂ D X) : KernelCommutationUpToUnits D X := by
  intro v
  obtain ⟨u, m, hu, hm, H⟩ := hH v
  have hmh := vEqK_mHat X v u m hu hm
  have hCi := Ci X hT h3b v u m (fun l hl => vEqK.ne_zero X (hu l hl)) H
  refine ⟨u, m, hu, hm, fun j hj => ⟨H j hj, hCi j hj, ?_, ?_, ?_⟩⟩
  · exact (Cii X v (mHat u m) hmh j hj).1
  · exact (Cii X v (mHat u m) hmh j hj).2
  · exact Ciii X D h3 h2b v u (mHat u m) hu hmh j hj
end Formalism.MainNotions.FormalGroupSystem.Pf
