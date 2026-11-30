-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadHomInjLoc_proof_e485ff9a8e7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:10.266145+00:00
-- url     : https://prove2.me/submissions/7b5cda94-a0d3-4f9c-aa1a-9ec9b551895c

import Mathlib
import Definitions.hex_13.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomInjLoc
import Definitions.hex_29.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsLocSectionsInj
import Definitions.hex_20.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackFaithful
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_6d.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHomInjLoc
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
import Theorems.hex_6f.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackFaithful_proof_7946925280f7
import Theorems.hex_d5.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadBundle_proof_97b6d71d1207
import Theorems.hex_0a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Model_VectorBundleRestrict_proof_7423c8d31f2c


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
namespace SpreadHomInjLoc
theorem _root_.solution (h₁ : LocSectionsInj.Statement) : SpreadHomInjLoc.Statement := by
  intro X f _ _ p U F G _ hG
  obtain ⟨m, hm, hpm, H⟩ := h₁ X f p
  refine ⟨m, hm, hpm, fun n hn hmn hpn ψ₁ ψ₂ e => ?_⟩
  set V : X.Opens := U ⊓ invOpen f n
  have hinj : ∀ W : (V : Scheme.{0}).Opens,
      Function.Injective ((baseChangeMap f (ZLoc p) ∣_ V).app W) := by
    intro W
    rw [morphismRestrict_app]
    refine (ConcreteCategory.bijective_of_isIso
      ((baseChange f (ZLoc p)).presheaf.map
        (eqToHom (image_morphismRestrict_preimage (baseChangeMap f (ZLoc p)) V W)).op)).1.comp
      (H n (fun h => hpn (Int.natCast_dvd_natCast.mp h)) (Int.natCast_dvd_natCast.mpr hmn) _ ?_)
    exact (V.ι_image_le W).trans inf_le_right
  have hG' : IsVectorBundle
      ((Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ≤ U))).obj G) :=
    hG.pullback_of_isOpenImmersion _
  refine PullbackFaithful.proof _ _ _ hinj _ _ hG' ψ₁ ψ₂ ?_
  unfold pullbackHomAlong at e
  rwa [cancel_epi, cancel_mono] at e
end SpreadHomInjLoc
end GroundTheory.Heights₂.Heights.Model
