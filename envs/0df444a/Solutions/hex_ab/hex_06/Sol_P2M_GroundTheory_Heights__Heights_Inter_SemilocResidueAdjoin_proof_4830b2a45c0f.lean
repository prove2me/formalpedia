-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueAdjoin_proof_4830b2a45c0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:10:50.844894+00:00
-- url     : https://prove2.me/submissions/8d4f80df-80fc-4fe0-832e-dfb18f6dc9b1

import Mathlib
import Definitions.hex_7b.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StSemilocResidueFrac
import Definitions.hex_ca.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocRankAdjoin
import Definitions.hex_3c.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueAdjoin
import Theorems.hex_5b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueAdjoin_isMultiHomogIdeal_ker_21573aa3f81a
import Theorems.hex_f1.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocRankAdjoin_chain_245c974d72d6
import Theorems.hex_a1.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Inter_primeSubfield_exists_div_aa375bf4250e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
namespace GroundTheory.Heights₂.Heights.Inter
namespace SemilocResidueAdjoin
theorem _root_.solution (hR : SemilocResidueFrac.Statement) (hT : ChartScalingIndep.Statement) :
    SemilocResidueAdjoin.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hZ hs hsP hW W' hW' _ G' i' hi'
  let F := (⊥ : Subfield G'.Φ)
  have hF : ∀ c : F, ∃ a b : ℤ, (b : F) ≠ 0 ∧ c = a / b := primeSubfield_exists_div
  have hx : ∀ k', G'.x' ⟨k', i' k'⟩ ≠ 0 := fun k' h => hi' k' (by
    rw [← G'.genericFibre_ker_target, RingHom.mem_ker, aeval_X, h])
  have hmh := SemilocResidueAdjoin.isMultiHomogIdeal_ker hF G'.x' (by rw [G'.genericFibre_ker_target]; exact hW'.1.2.1)
  rw [hR K ι K' ι' κ v P' n s α W hv hP' hZ hs hsP hW W' hW' G' i' hi' F hF,
    SemilocRankAdjoin.chain hT G' i' F hv hx hmh]
end SemilocResidueAdjoin
end GroundTheory.Heights₂.Heights.Inter
