-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.pEpsIff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:17.104063+00:00
-- url     : https://prove2.me/submissions/184532b7-3592-481a-a8fd-9cd989f4ec1b

import Mathlib
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
import Definitions.hex_c3.hex_9d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AgreeOfAdjoin
import Definitions.hex_22.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjEqNegOfSq
import Definitions.hex_0e.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PEpsIff
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ConjugateMembership_conj_eq_neg_of_sq
import Theorems.hex_37.hex_61.Thm_GlobalTheory_EigenNorm_conj_eq_neg_of_sq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_a4.Thm_UpperTheory_Reformulated_B_Qk58_agree_of_adjoin
import Theorems.hex_67.hex_d0.Thm_UpperTheory_Reformulated_B_Qk60_conj_eq_neg_of_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField
namespace UpperTheory.Gal.CertificateRingHomMap
private theorem agree_of_adjoin {E : Type} [Field E] [NumberField E] (φ ψ : E →+* ℂ) {a b : E}
    (h : φ a = ψ a) (hb : b ∈ IntermediateField.adjoin ℚ {a}) : φ b = ψ b :=
  _root_.UpperTheory.Reformulated.B.Qk58.agree_of_adjoin φ ψ h hb
private theorem conj_eq_neg_of_sq {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : z ^ 2 = -(d : ℂ)) :
    (starRingEnd ℂ) z = -z :=
  _root_.UpperTheory.Reformulated.B.Qk60.conj_eq_neg_of_sq hd hz
end UpperTheory.Gal.CertificateRingHomMap
end
end

set_option autoImplicit false
noncomputable section
open NumberField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution : EpsIff := by
  intro E _ _ _ d x ω hd hx hω hx' τ φ
  have hτ : (τ x) ^ 2 = -(d : ℂ) := by
    rw [← map_pow, hx, map_neg, map_natCast]
  have hc : ComplexEmbedding.conjugate τ x = -τ x := by
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact conj_eq_neg_of_sq hd hτ
  constructor
  · intro h
    have h' : φ ω = ComplexEmbedding.conjugate τ ω := by
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact h
    rw [agree_of_adjoin φ _ h' hx', hc]
  · intro h
    have h' : φ x = ComplexEmbedding.conjugate τ x := by rw [h, hc]
    rw [agree_of_adjoin φ _ h' hω, ComplexEmbedding.conjugate_coe_eq]
end UpperTheory.Gal.CertificateRingHomMap
