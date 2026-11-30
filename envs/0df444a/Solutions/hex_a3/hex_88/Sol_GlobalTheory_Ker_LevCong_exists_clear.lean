-- Prove2me | solution 1 for GlobalTheory.Ker.LevCong.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:00:09.098428+00:00
-- url     : https://prove2.me/submissions/f94f2f14-8973-455b-ba4a-4bf91ada0350

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.LevCong
private theorem algebraMap_ringOfIntegers_mem_intAf {F : Type} [Field F] [NumberField F] (s : 𝓞 F) : algebraMap F (Af F) (s : F) ∈ intAf F := by
  intro v
  rw [AlgHom.commutes]
  exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem (R := 𝓞 F) (K := F) (v := v) s
private theorem exists_pow_evalV_mul_mem_adicCompletionIntegers {F : Type} [Field F] [NumberField F] (β : Af F) (v : HeightOneSpectrum (𝓞 F)) : ∃ n : ℕ, ∀ t : 𝓞 F, t ∈ v.asIdeal ^ n →
    evalV F v (algebraMap F (Af F) (t : F) * β) ∈ v.adicCompletionIntegers F := by
  have hm : ∃ m : ℕ, Valued.v (evalV F v β) ≤ WithZero.exp (m : ℤ) := by
    by_cases h0 : Valued.v (evalV F v β) = 0
    · exact ⟨0, by rw [h0]; exact zero_le'⟩
    · refine ⟨(WithZero.log (Valued.v (evalV F v β))).toNat, ?_⟩
      conv_lhs => rw [← WithZero.exp_log h0]
      exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, fun t ht => ?_⟩
  have hv1 : Valued.v (algebraMap F (Fv F v) (t : F)) = v.intValuation t := by
    have e1 := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) (t : F)
    have e2 := IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (v := v) (K := F) t
    exact e1.trans e2
  have ht' : v.intValuation t ≤ WithZero.exp (-(m : ℤ)) :=
    (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem (v := v) t m).mpr ht
  rw [map_mul, AlgHom.commutes, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hv1]
  calc v.intValuation t * Valued.v (evalV F v β) ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (m : ℤ) :=
        mul_le_mul' ht' hm
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}
end Gen
variable {D : D7}
end GlobalTheory.Ker.LevCong
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevCong
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}
namespace GlobalTheory.Ker.LevCong
theorem _root_.solution (I : Ideal (𝓞 F)) (β : Af F)
    (hβ : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → evalV F v β ∈ v.adicCompletionIntegers F) :
    ∃ s : 𝓞 F, Ideal.span {s} ⊔ I = ⊤ ∧ algebraMap F (Af F) s * β ∈ intAf F := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) | evalV F v β ∉ v.adicCompletionIntegers F}.Finite :=
    Filter.eventually_cofinite.mp β.2
  choose n hn using exists_pow_evalV_mul_mem_adicCompletionIntegers β
  let J : Ideal (𝓞 F) := ∏ v ∈ hfin.toFinset, v.asIdeal ^ n v
  have hJI : J ⊔ I = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq]
    refine IsCoprime.prod_left fun v hv => IsCoprime.pow_left ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    have hnot : ¬ I ≤ v.asIdeal := fun h => (hfin.mem_toFinset.mp hv) (hβ v h)
    exact v.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left (fun h => hnot (le_sup_right.trans h.ge)))
  have h1 : (1 : 𝓞 F) ∈ J ⊔ I := by rw [hJI]; exact Submodule.mem_top
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h1
  refine ⟨s, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    exact Submodule.mem_sup.mpr ⟨s, Ideal.mem_span_singleton_self s, t, ht, hst⟩
  · intro v
    by_cases hv : v ∈ hfin.toFinset
    · exact hn v s ((Ideal.prod_le_inf.trans (Finset.inf_le hv)) hs)
    · have hβv : evalV F v β ∈ v.adicCompletionIntegers F :=
        not_not.mp fun h => hv (hfin.mem_toFinset.mpr h)
      rw [map_mul]
      exact mul_mem (algebraMap_ringOfIntegers_mem_intAf s v) hβv
end GlobalTheory.Ker.LevCong
