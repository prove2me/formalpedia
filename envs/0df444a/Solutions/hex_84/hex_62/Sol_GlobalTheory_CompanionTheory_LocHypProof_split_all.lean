-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHypProof.split_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:20:34.699705+00:00
-- url     : https://prove2.me/submissions/276e4b3a-5109-431b-a90a-51425a8175d7

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_01.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReductionStatement
import Definitions.hex_3e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFactsStatement
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_e2.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquivStatement
import Definitions.hex_0e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitConditionsOfEquivStatement
import Definitions.hex_d6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerIndexNeZeroStatement
import Definitions.hex_10.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedDoubleCosetsStatement
import Definitions.hex_a2.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartLeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
import Definitions.hex_28.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonsplitPlacePairEquivStatement
import Definitions.hex_4d.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatementStatement
import Definitions.hex_4c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuousStatement
import Definitions.hex_5f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAllStatement
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyOfSectionPlacesStatement
import Definitions.hex_2e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionMeetsAbovePlaceStatement
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCharpolySeparableOfEllipticStatement
import Definitions.hex_c4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElementStatement
import Definitions.hex_3d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHypothesesHold
import Theorems.hex_ac.hex_4a.Thm_GlobalTheory_CompanionTheory_LocHypProof_split_index
import Theorems.hex_96.hex_27.Thm_GlobalTheory_CompanionTheory_LocHypProof_split_fin
import Theorems.hex_d0.hex_fd.Thm_GlobalTheory_CompanionTheory_LocHypProof_split_cpt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b6.hex_cf.Thm_GlobalTheory_CompanionTheory_LocalHypotheses_mem_twCent_swTw
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_CompanionTheory_SplitCpt_split_cpt
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHypProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LocHypProof
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (σ : H →* H) (K K₁ K₂ : Subgroup H)
    (d d' : H) (f₁ f₂ : H → ℂ) (hσc : Continuous σ) (hσ : ∀ g, σ (σ g) = g) (hσK : ∀ k ∈ K, σ k ∈ K)
    (hKo : IsOpen (K : Set H)) (hKc : IsCompact (K : Set H)) (hKo₁ : IsOpen (K₁ : Set H)) (hKo₂ : IsOpen (K₂ : Set H))
    (hH₁ : IsHecke K₁ f₁) (hH₂ : IsHecke K₂ f₂) (hG : PositivityTheory.Rg.BcB.G8.Fin.Good (MonoidHom.id H) K (d * σ d'))
    (hL : ∀ C : Set H, IsCompact C → {q : DoubleCoset.Quotient (twCent (MonoidHom.id H) (d * σ d') : Set H) (K : Set H) |
      ∃ k ∈ K, (Quotient.out q * k)⁻¹ * (d * σ d') * MonoidHom.id H (Quotient.out q * k) ∈ C}.Finite) :
    LocConds (swTw σ) (K.prod K) (d, d') (fun y => f₁ y.1 * f₂ (σ y.2)) := by
  have hcomm : ∀ x ∈ twCent (swTw σ) (d, d'), ∀ y ∈ twCent (swTw σ) (d, d'), x * y = y * x := by
    intro x hx y hy
    obtain ⟨x₁, e₁⟩ := (mem_twCent_swTw σ hσ d d' x).1 hx
    obtain ⟨y₁, e₂⟩ := (mem_twCent_swTw σ hσ d d' y).1 hy
    have c := hG.1 _ x₁ _ y₁
    refine Prod.ext c ?_
    show x.2 * y.2 = y.2 * x.2
    rw [e₁, e₂]
    have c' : σ x.1 * σ y.1 = σ y.1 * σ x.1 := by rw [← map_mul, c, map_mul]
    calc d' * σ x.1 * d'⁻¹ * (d' * σ y.1 * d'⁻¹) = d' * (σ x.1 * σ y.1) * d'⁻¹ := by group
      _ = d' * (σ y.1 * σ x.1) * d'⁻¹ := by rw [c']
      _ = _ := by group
  have hσc' : Continuous (swTw σ) := (hσc.comp continuous_snd).prodMk (hσc.comp continuous_fst)
  refine ⟨hcomm, ?_, ?_, split_cpt σ _ d d' hσc hσ hKo hKc hσK hG⟩
  · have hc2 : IsCompact ((K.prod K : Subgroup (H × H)) : Set (H × H)) := by
      rw [Subgroup.coe_prod]; exact hKc.prod hKc
    have ho2 : IsOpen ((K₁.prod (K₂.comap σ) : Subgroup (H × H)) : Set (H × H)) := by
      rw [Subgroup.coe_prod]; exact hKo₁.prod (hKo₂.preimage hσc)
    refine split_index (swTw σ) (K.prod K) (K₁.prod (K₂.comap σ)) (d, d') (fun y => f₁ y.1 * f₂ (σ y.2)) hσc' hc2 ho2 ?_
    rintro ⟨k₁, k₂⟩ ⟨hk₁, hk₂⟩ ⟨x₁, x₂⟩
    have hk₂' : σ k₂ ∈ K₂ := hk₂
    constructor
    · show f₁ (k₁ * x₁) * f₂ (σ (k₂ * x₂)) = f₁ x₁ * f₂ (σ x₂)
      rw [(hH₁.2 k₁ hk₁ x₁).1, map_mul, (hH₂.2 _ hk₂' _).1]
    · show f₁ (x₁ * k₁) * f₂ (σ (x₂ * k₂)) = f₁ x₁ * f₂ (σ x₂)
      rw [(hH₁.2 k₁ hk₁ x₁).2, map_mul, (hH₂.2 _ hk₂' _).2]
  · refine split_fin σ K d d' (fun y => f₁ y.1 * f₂ (σ y.2)) (tsupport f₁) (σ '' tsupport f₂) hσc hσ hKo hKc hσK hH₁.1 (hH₂.1.image hσc) ?_ hL
    intro y hy
    have h1 : f₁ y.1 ≠ 0 := left_ne_zero_of_mul hy
    have h2 : f₂ (σ y.2) ≠ 0 := right_ne_zero_of_mul hy
    exact ⟨subset_tsupport _ h1, σ y.2, subset_tsupport _ h2, hσ _⟩
end GlobalTheory.CompanionTheory.LocHypProof
