-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radial_operator_locality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:11:06.835489+00:00
-- url     : https://prove2.me/submissions/f8825cde-1e92-4eb1-8032-3b5c66d00ae9

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_af.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialOperatorLocality
import Theorems.hex_24.hex_67.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LocOp_opAdj_congr_GV
import Theorems.hex_a7.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LocOp_opApply_congr_GV
import Theorems.hex_8c.hex_48.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_isOpen_OmPlus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDOpLocal := by
  intro k r Wp Wq _ _ _ _ _ _ D Θ f₁ f₂ h g hg
  have hO := Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet.isOpen_OmPlus (k := k) (r := r) D.z D.z'
  have h' : ∀ x ∈ B.GV k r, x ∈ Q.OmPlus k r D.z D.z' → f₁ x = f₂ x := fun x hx hxO => h x ⟨hx, hxO⟩
  exact ⟨Formalism.FourierDecayAlt.P.CutMP.JA.LocOp.opApply_congr_GV Θ hO h' g hg.1 hg.2,
    Formalism.FourierDecayAlt.P.CutMP.JA.LocOp.opAdj_congr_GV Θ hO h' g hg.1 hg.2⟩
end Formalism.FourierDecayAlt.P.CutSE
