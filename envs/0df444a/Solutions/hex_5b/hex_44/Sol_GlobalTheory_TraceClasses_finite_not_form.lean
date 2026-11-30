-- Prove2me | solution 1 for GlobalTheory.TraceClasses.finite_not_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:24.603454+00:00
-- url     : https://prove2.me/submissions/169ef414-c1d2-45fd-82c8-5d9706a65ec2

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_TraceClasses_exists_finite_decomp
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_TraceClasses_form_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_QNorm_exists_integral_sq_sub_mul_sq_of_unit
import Theorems.hex_ae.hex_f5.Thm_GlobalTheory_QNorm_finite_valuation_ne_one
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}
namespace GlobalTheory.TraceClasses
theorem _root_.solution {d : K} (hd : d ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ u : (v.adicCompletion F ⊗[F] K)ˣ,
      ((algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] K)).comp
        (v.adicCompletionIntegers F).subtype).IsIntegralElem u ∧
      ((algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] K)).comp
        (v.adicCompletionIntegers F).subtype).IsIntegralElem (u⁻¹ : (v.adicCompletion F ⊗[F] K)ˣ) ∧
      ¬ IsValue (1 ⊗ₜ d) (u : v.adicCompletion F ⊗[F] K)}.Finite := by
  obtain ⟨ψ, h1, hb, hi⟩ := exists_finite_decomp F K
  refine (((GlobalTheory.QNorm.finite_valuation_ne_one K (Units.mk0 2 two_ne_zero)).union
    (GlobalTheory.QNorm.finite_valuation_ne_one K (Units.mk0 d hd))).image fun w => w.under (𝓞 F)).subset ?_
  rintro v ⟨u, hu, hu', hn⟩
  by_contra hv
  refine hn ((form_iff (ψ v) (h1 v) (hb v) d u).2 fun w => ?_)
  have hw : ¬ (w.1.valuation K 2 ≠ 1 ∨ w.1.valuation K d ≠ 1) := fun h => hv ⟨w.1, h, w.2⟩
  rw [not_or, not_not, not_not] at hw
  have key : ∀ x : K, Valued.v (algebraMap K (w.1.adicCompletion K) x) = w.1.valuation K x :=
    fun x => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.1 x
  have hint : ∀ z, ((algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] K)).comp
      (v.adicCompletionIntegers F).subtype).IsIntegralElem z → Valued.v (ψ v w z) ≤ 1 := by
    rintro z ⟨p, hp, hz⟩
    let g : v.adicCompletionIntegers F →+* w.1.adicCompletionIntegers K :=
      (((ψ v w).comp (algebraMap _ _)).comp (v.adicCompletionIntegers F).subtype).codRestrict _
        fun a => hi v w a a.2
    have : IsIntegral (w.1.adicCompletionIntegers K) (ψ v w z) := by
      refine ⟨p.map g, hp.map g, ?_⟩
      rw [Polynomial.eval₂_map, ← map_zero (ψ v w), ← hz, Polynomial.hom_eval₂]
      rfl
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := w.1.adicCompletion K)).1 this
    rw [← hy]
    exact y.2
  have h3 : Valued.v (ψ v w u) * Valued.v (ψ v w (u⁻¹ : (v.adicCompletion F ⊗[F] K)ˣ)) = 1 := by
    rw [← map_mul, ← map_mul, u.mul_inv, map_one, map_one]
  have h4 : Valued.v (ψ v w u) = 1 :=
    le_antisymm (hint _ hu) (h3 ▸ mul_le_of_le_one_right' (hint _ hu'))
  obtain ⟨x, -, y, -, h⟩ := GlobalTheory.QNorm.exists_integral_sq_sub_mul_sq_of_unit K w.1
    (algebraMap K _ d) (ψ v w u)
    (by rw [← map_ofNat (algebraMap K (w.1.adicCompletion K)) 2]; exact (key _).trans hw.1)
    (by rw [key, hw.2]) h4
  exact ⟨x, y, h⟩
end GlobalTheory.TraceClasses
