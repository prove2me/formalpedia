-- Prove2me | solution 1 for GlobalTheory.AbsDifferent.intValuation_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:36:50.620191+00:00
-- url     : https://prove2.me/submissions/c9a52e54-0c99-4abc-87f1-47aaf6a4e21a

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_0f.hex_d9.Thm_GlobalTheory_HTConst_exists_intValuation_eq
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_4f.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_liesOver_span
import Theorems.hex_e3.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_span_nat_ne_bot
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)
namespace GlobalTheory.AbsDifferent
theorem _root_.solution {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) (hpw : (p : 𝓞 E) ∈ P.asIdeal) :
    P.intValuation (p : 𝓞 E) = WithZero.exp (-((Formalism.BasicNotions.eWL E P : ℕ) : ℤ)) := by
  haveI := Fact.mk hp
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨n, hn⟩ := GlobalTheory.HTConst.exists_intValuation_eq P hp0
  haveI := ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.liesOver_span E p hp P.isPrime hpw
  have hmap : Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 E)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have he : Formalism.BasicNotions.eWL E P = (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P.asIdeal := by
    rw [Formalism.BasicNotions.eWL, Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) P.asIdeal (by rw [hmap]; exact ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.span_nat_ne_bot p), hmap]
  have h1 : (p : 𝓞 E) ∈ P.asIdeal ^ n := (P.intValuation_le_pow_iff_mem _ n).1 hn.le
  have h2 : (p : 𝓞 E) ∉ P.asIdeal ^ (n + 1) := fun hc => by
    have := (P.intValuation_le_pow_iff_mem _ (n + 1)).2 hc
    rw [hn, WithZero.exp_le_exp] at this
    push_cast at this
    omega
  have h3 := Ideal.count_normalizedFactors_eq (p := P.asIdeal) (x := Ideal.span {(p : 𝓞 E)}) (n := n)
    ((Ideal.span_singleton_le_iff_mem _).2 h1) (fun hc => h2 ((Ideal.span_singleton_le_iff_mem _).1 hc))
  rw [hn, he, h3]
end GlobalTheory.AbsDifferent
