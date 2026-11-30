-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadHomInj_proof_6d05caed8542
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:13.417548+00:00
-- url     : https://prove2.me/submissions/7b29c52c-9b3d-474f-bdf7-ef1eb7602c9f

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_89.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsGenericSections
import Definitions.hex_5f.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsPullbackFaithful
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_4b.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHomInj
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
namespace GroundTheory.Heights₂.Heights.Model
namespace SpreadHomInj
theorem _root_.solution (h₁ : GenericSectionsInj.Statement)
    (h₂ : PullbackFaithful.Statement.{0}) : SpreadHomInj.Statement := by
  intro X f _ _ a ha F G hF hG
  obtain ⟨m, hm, H⟩ := h₁ X f
  refine ⟨m, hm, fun n hn hmn ψ₁ ψ₂ e => ?_⟩
  have hk : IsUnit (((a : ℤ) * n : ℤ) : ℚ) := isUnit_intCast_rat _ (by positivity)
  have hG' : IsVectorBundle
      ((Scheme.Modules.pullback (X.homOfLE (invOpen_mul_le_left f a n))).obj G) :=
    hG.pullback_of_isOpenImmersion _
  refine h₂ _ _ (toInvOpen f ℚ ((a : ℤ) * n) hk)
    (H _ hk (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hmn) _)) _ _ hG' ψ₁ ψ₂ ?_
  unfold pullbackHomAlong at e
  rwa [cancel_epi, cancel_mono] at e
end SpreadHomInj
end GroundTheory.Heights₂.Heights.Model
