-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadHomLoc_proof_573fbbfa3f2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:43:05.134873+00:00
-- url     : https://prove2.me/submissions/b062e6c8-5782-468d-9060-3683394054a1

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_6c.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomLoc
import Definitions.hex_be.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsDescendHom
import Definitions.hex_f6.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsPullInjLoc
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomSectionsLoc
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom
import Definitions.hex_5d.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHomLoc
import Theorems.hex_1a.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998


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
namespace SpreadHomLoc
theorem _root_.solution (h₁ : DescendHom.Statement) (h₂ : PullInjLoc.Statement)
    (h₃ : SpreadHomSectionsLoc.Statement) : SpreadHomLoc.Statement := by
  intro X f _ _ p U F G hF hG φ
  obtain ⟨m₁, hm₁, hp₁, H₁⟩ := h₂ X f p U G hG
  obtain ⟨m₂, hm₂, hp₂, H₂⟩ := h₃ X f p U F G hF hG φ
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun h => ((Nat.Prime.dvd_mul p.2).1 h).elim hp₁ hp₂,
    fun n hn hmn hpn => ?_⟩
  have hle : U ⊓ invOpen f n ≤ U := inf_le_left
  have hunit : IsUnit (((n : ℤ) : ℤ) : ZLoc p) :=
    isUnit_intCast_zLoc p n (by exact_mod_cast hpn)
  have hrange : Set.range (baseChangeMap f (ZLoc p) ∣_ U) ⊆ Set.range (X.homOfLE hle) := by
    rintro _ ⟨y, rfl⟩
    have hy : ((baseChangeMap f (ZLoc p) ∣_ U) y).1 ∈ invOpen f n := by
      rw [morphismRestrict_base_coe]
      have := range_baseChangeMap_subset f (ZLoc p) n hunit ⟨y.1, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    exact ⟨⟨_, ((baseChangeMap f (ZLoc p) ∣_ U) y).2, hy⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
  have e₂ : IsOpenImmersion.lift (X.homOfLE hle) _ hrange ≫ X.homOfLE hle =
      baseChangeMap f (ZLoc p) ∣_ U := IsOpenImmersion.lift_fac _ _ _
  have hR : ∀ V : (U : Scheme.{0}).Opens, V ≤ (X.homOfLE hle).opensRange →
      V ≤ invOpen (U.ι ≫ f) n := by
    intro V hV x hx
    have := hV hx
    rw [Scheme.opensRange_homOfLE] at this
    exact this.2
  obtain ⟨ψ, hψ⟩ := h₁ _ _ _ (X.homOfLE hle) _ _ e₂ F G φ
    (fun V hV => H₁ n hn (dvd_of_mul_right_dvd hmn) hpn V (hR V hV))
    (fun V hV => H₂ n hn (dvd_of_mul_left_dvd hmn) hpn V (hR V hV))
  refine ⟨ψ, ?_⟩
  have eg : Scheme.homOfLE _ ((baseChangeMap f (ZLoc p)).preimage_mono hle) ≫
      IsOpenImmersion.lift (X.homOfLE hle) _ hrange =
      baseChangeMap f (ZLoc p) ∣_ (U ⊓ invOpen f n) := by
    rw [← cancel_mono (X.homOfLE hle), Category.assoc, e₂,
      morphismRestrict_homOfLE (baseChangeMap f (ZLoc p)) _ U hle]
  rw [← hψ, pullbackHomAlong_trans e₂ (morphismRestrict_homOfLE (baseChangeMap f (ZLoc p)) _ U hle).symm
    eg rfl]
end SpreadHomLoc
end GroundTheory.Heights₂.Heights.Model
