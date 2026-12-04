-- Prove2me | solution 1 for GlobalTheory.AdmChars.exists_genAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:43.728813+00:00
-- url     : https://prove2.me/submissions/d9c4e624-5873-46de-ad32-fc18301a96fd

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_82.hex_77.Thm_GlobalTheory_AdmChars_exists_order
import Theorems.hex_f1.hex_84.Thm_GlobalTheory_AdmChars_GenAway_mul
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_AdmChars_genAway_of_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_AdicValuationCountFactors_valuation_eq_exp_neg_count
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.AdmChars
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)), (∀ v ∈ S, v ∉ T) ∧ ∀ J, ∃ α, GenAway S J α := by
  have : Finite ((FractionalIdeal (𝓞 E)⁰ E)ˣ ⧸ (toPrincipalIdeal (𝓞 E) E).range) :=
    Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 E) E).toEquiv
  choose a ha using fun q : (FractionalIdeal (𝓞 E)⁰ E)ˣ ⧸ (toPrincipalIdeal (𝓞 E) E).range =>
    exists_order T fun v => FractionalIdeal.count E v (q.out : FractionalIdeal (𝓞 E)⁰ E)
  have hfin : (⋃ q, {v : HeightOneSpectrum (𝓞 E) | v.valuation E (a q : E) ≠
      exp (-FractionalIdeal.count E v (q.out : FractionalIdeal (𝓞 E)⁰ E))}).Finite := by
    refine Set.finite_iUnion fun q => ?_
    have := (FractionalIdeal.finite_factors (q.out : FractionalIdeal (𝓞 E)⁰ E)).and
      (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a q : E)))
    refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ?_
    rw [GlobalTheory.Idele.valuation_eq_exp_neg_count v (a q).ne_zero, h.1, h.2]
  refine ⟨hfin.toFinset, fun v hv hT => ?_, fun J => ?_⟩
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (hfin.mem_toFinset.1 hv)
    exact hq (ha q v hT)
  · obtain ⟨⟨_, β, rfl⟩, hβ⟩ := QuotientGroup.mk_out_eq_mul (toPrincipalIdeal (𝓞 E) E).range J
    have h1 : GenAway hfin.toFinset (QuotientGroup.mk J : _ ⧸ (toPrincipalIdeal (𝓞 E) E).range).out
        (a (QuotientGroup.mk J)) := fun v hv => by
      by_contra h
      exact hv (hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨_, h⟩))
    have h2 := h1.mul (genAway_of_eq _ (coe_toPrincipalIdeal β⁻¹))
    rw [hβ, map_inv, mul_inv_cancel_right] at h2
    exact ⟨_, h2⟩
end GlobalTheory.AdmChars
