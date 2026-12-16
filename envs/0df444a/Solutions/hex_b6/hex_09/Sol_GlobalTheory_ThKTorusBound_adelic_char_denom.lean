-- Prove2me | solution 1 for GlobalTheory.ThKTorusBound.adelic_char_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:07.42878+00:00
-- url     : https://prove2.me/submissions/1d2cbf01-a0b5-4b46-9ce0-18ae771ada71

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBound
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_1a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportDenom
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterTrivialOnSmallIdeles
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLevelConductorCompatible
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsDifferBySymplecticMatrix
import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_68.hex_14.Thm_GlobalTheory_PsiTriv_exists_nat_trivial
import Theorems.hex_d7.hex_dd.Thm_GlobalTheory_SWQ_FinAnnih_norm_le_one_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_24.hex_97.Thm_GlobalTheory_ThetaDenom_std_char_denom
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory.ThetaDenom
open GlobalTheory GlobalTheory.ThKTorusBound
open scoped Classical
namespace GlobalTheory.ThKTorusBound
theorem _root_.solution {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : AF F, (∀ t : AF F, t.1 = 0 → (∀ v, ‖evFin F v t‖ ≤ 1) → ψ (x * t) = 1) →
      ∀ v : Pl F, evFin F v ((D : AF F) * x) ∈ v.adicCompletionIntegers F := by
  obtain ⟨D, hD, hcond⟩ := std_char_denom ψ hψ
  obtain ⟨m, hm, htriv⟩ := GlobalTheory.PsiTriv.exists_nat_trivial ψ hψ.1
  refine ⟨D, hD, fun x hx v => ?_⟩
  obtain ⟨ξ, a, ha, hxa⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat F m hm).1 x.2
  set A : AF F := ((0 : InfiniteAdeleRing F), a) with hA
  have hAv : ∀ v : Pl F, evFin F v A ∈ v.adicCompletionIntegers F := fun v => ha v
  have hev : ∀ v : Pl F, evFin F v x = algebraMap F (Fv F v) ξ + (m : Fv F v) * evFin F v A := fun v => by
    have e1 : evFin F v x = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v x.2 := rfl
    have e2 : evFin F v A = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v a := rfl
    rw [e1, e2, hxa, map_add, map_nsmul, AlgHom.commutes, nsmul_eq_mul]
  have hsplit : ∀ t : AF F, t.1 = 0 → x * t = algebraMap F (AF F) ξ * t + (m : AF F) * A * t := fun t ht => by
    refine Prod.ext ?_ ?_
    · change x.1 * t.1 = (algebraMap F (AF F) ξ).1 * t.1 + ((m : AF F) * A).1 * t.1
      rw [ht, mul_zero, mul_zero, mul_zero, add_zero]
    · change x.2 * t.2 = algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ * t.2 + (m : FiniteAdeleRing (𝓞 F) F) * a * t.2
      rw [hxa, nsmul_eq_mul, add_mul]
  obtain ⟨o, ho⟩ := hcond ξ fun t ht0 ht1 => by
    have h1 := hx t ht0 ht1
    have h2 : ψ ((m : AF F) * A * t) = 1 := by
      refine htriv _ ?_ fun v => ?_
      · change ((m : AF F) * A).1 * t.1 = 0
        rw [ht0, mul_zero]
      · rw [map_mul, map_mul, map_natCast, norm_mul, norm_mul, mul_assoc]
        exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀
          (Valued.toNormedField.norm_le_one_iff.2 (hAv v)) (norm_nonneg _) (ht1 v))
    rwa [hsplit t ht0, AddChar.map_add_eq_mul, h2, mul_one] at h1
  have ho' : (D : Fv F v) * algebraMap F (Fv F v) ξ ∈ v.adicCompletionIntegers F := by
    rw [← map_natCast (algebraMap F (Fv F v)) D, ← map_mul, ho]
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v o
  rw [map_mul, map_natCast, hev, mul_add]
  exact add_mem ho' (mul_mem (natCast_mem _ D) (mul_mem (natCast_mem _ m) (hAv v)))
end GlobalTheory.ThKTorusBound
