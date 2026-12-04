-- Prove2me | solution 1 for GlobalTheory.KeyKa.KaHol.kaVal_locally_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:54.557759+00:00
-- url     : https://prove2.me/submissions/fbf3377e-7312-40c7-8eb9-73b81a806ac0

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
import Theorems.hex_c0.hex_ff.Thm_GlobalTheory_KeyKa_KaHol_det_scale_ne_zero
import Theorems.hex_39.hex_6c.Thm_GlobalTheory_KeyKa_KaHol_exists_kaVal
import Theorems.hex_e7.hex_d5.Thm_GlobalTheory_KeyKa_KaHol_exists_simpleZeros
import Theorems.hex_d9.hex_7f.Thm_GlobalTheory_KeyKa_KaHol_isLevel_sum
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_KeyKa_KaHol_differentiableOn_jacAn
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_KeyKa_KaHol_differentiableOn_formC
import Theorems.hex_1d.hex_22.Thm_GlobalTheory_KeyKa_KaHol_exists_data
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_1e.hex_67.Thm_GlobalTheory_HolZeros_simple_zeros_move_holomorphically
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_ba.hex_0f.Thm_GlobalTheory_KeyKa_LevelBasis_exists_levBasis
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_2b.hex_15.Thm_GlobalTheory_TorsionHolomorphic_exists_differentiableOn_torsSq
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_TorsionUnique_torsSq_unique
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_isOpen_phDom
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KaHol
namespace GlobalTheory.KeyKa.KaHol
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (g : ℕ) (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin g → ℂ) (p₀ : (Fin g → Fin g → ℂ)) (x₀ : KeyIn ℂ) (h₀ : x₀.P.g = g) (u₀ : HolUnif x₀.P.A x₀.P.L g) (s₀ : Fin x₀.P.g → RR x₀ n) (κ₀ : ℂˣ), charHalf g a b → admitted g n l l' al → p₀ ∈ Key.phDom g → Wit x₀ h₀ u₀ (per p₀) a b → KaVal x₀ n l l' al s₀ κ₀ → ∃ (W : Set (Fin g → Fin g → ℂ)) (V : (Fin g → Fin g → ℂ) → ℂ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ Key.phDom g ∧ DifferentiableOn ℂ V W ∧ ∀ p ∈ W, ∀ (x : KeyIn ℂ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g), Wit x h u (per p) a b → ∃ (s : Fin x.P.g → RR x n) (κ : ℂˣ), KaVal x n l l' al s κ ∧ (κ : ℂ) = V p := by
  intro laws hT g n l l' al a b p₀ x₀ h₀ u₀ s₀ κ₀ hab hadm hp₀ hW₀ hk₀
  obtain ⟨F₀, z₀, hF₀, hz₀⟩ := exists_simpleZeros hT hab x₀ h₀ u₀ hW₀ s₀ κ₀ hk₀
  obtain ⟨B, hB⟩ := LevelBasis.exists_levBasis g a b n hab (by have := hadm.1; omega)
  choose T hT₀ using fun i => ((hB.2 p₀ hp₀).2 _ (hF₀ i)).exists
  let F : Fin g → (Fin g → Fin g → ℂ) → (Fin g → ℂ) → ℂ := fun i p y => ∑ k, T i k * B k p y
  have hF : ∀ i, HolFam (Key.phDom g) (F i) := fun i =>
    DifferentiableOn.fun_sum fun k _ => DifferentiableOn.const_mul (hB.1 k) _
  have hL : ∀ i, ∀ p ∈ Key.phDom g, IsLevel (per p) a b n (F i p) := fun i p hp =>
    isLevel_sum (hB.2 p hp).1 _
  obtain rfl : F₀ = fun i => F i p₀ := funext fun i => funext (hT₀ i)
  obtain ⟨W₁, z, hW₁, hp₁, hd₁, hzp, hz, hG⟩ :=
    HolZeros.simple_zeros_move_holomorphically g n _ a b F p₀ z₀ hp₀ hF hL hz₀
  replace hG : ∀ p ∈ W₁, SimpleZeros (per p) (fun i => F i p) (z p) := hG
  obtain ⟨Th, m, lam, k1, k2, k3, k4, k5, k6⟩ := exists_data laws hT hab hadm.2.1 al hadm.2.2.2 hF hL hd₁ hz
    fun p hp => (hG p hp).1
  obtain ⟨Th', m', lam', k1', k2', k3', k4', k5', k6'⟩ := exists_data laws hT hab (hadm.2.1.trans hadm.2.2.1) al
    hadm.2.2.2 hF hL hd₁ hz fun p hp => (hG p hp).1
  have main := fun p (hp : p ∈ W₁) x h u hx => exists_kaVal laws hT hab hadm x h u hx (fun i => hL i p (hd₁ hp))
    (hG p hp) _ (k1 p (hd₁ hp)) _ (k2 p (hd₁ hp)) (fun j => lam j p) (k4 p (hd₁ hp) x h u hx)
    _ (k1' p (hd₁ hp)) _ (k2' p (hd₁ hp)) (fun j => lam' j p) (k4' p (hd₁ hp) x h u hx)
  obtain ⟨-, -, t₀, t₀', -, ht₀, ht₀', hl₀, -⟩ := main p₀ hp₁ x₀ h₀ u₀ hW₀
  obtain ⟨W₂, t, hW₂, hp₂, hd₂, ht, htt⟩ :=
    TorsionHolomorphic.exists_differentiableOn_torsSq _ _ kdeg _ W₁ p₀ t₀ hW₁ hp₁ k5 k6 ht₀
  obtain ⟨W₃, t', hW₃, hp₃, hd₃, ht', htt'⟩ :=
    TorsionHolomorphic.exists_differentiableOn_torsSq _ _ kdeg _ W₁ p₀ t₀' hW₁ hp₁ k5' k6' ht₀'
  have hn := (GlobalTheory.isOpen_phDom g).mem_nhds hp₀
  have hev : ∀ᶠ p in nhds p₀, p ∈ W₂ ∧ p ∈ W₃ ∧ ∀ j ∈ Set.Iic g, lam j p ≠ 0 ∧ lam' j p ≠ 0 := by
    refine Filter.Eventually.and (hW₂.mem_nhds hp₂) (Filter.Eventually.and (hW₃.mem_nhds hp₃) ?_)
    refine (Filter.eventually_all_finite (Set.finite_Iic g)).2 fun j hj => ?_
    exact (((k3 j hj).differentiableAt hn).continuousAt.eventually_ne (hl₀ j hj).1).and
      (((k3' j hj).differentiableAt hn).continuousAt.eventually_ne (hl₀ j hj).2)
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hev
  have s₂ : W ⊆ W₂ := fun p hp => (hW p hp).1
  have s₃ : W ⊆ W₃ := fun p hp => (hW p hp).2.1
  have s₁ : W ⊆ W₁ := s₂.trans hd₂
  have s₀ : W ⊆ Key.phDom g := s₁.trans hd₁
  refine ⟨W, fun p => formC g n l l' (t p) (t' p) (fun j => lam j p) (fun j => lam' j p)
    (jacAn (fun i => F i p) (z p)), hWo, hpW, s₀, ?_, fun p hp x h u hx => ?_⟩
  · refine differentiableOn_formC n l l' (ht.mono s₂) (ht'.mono s₃) (differentiableOn_jacAn hF s₀ (hz.mono s₁))
      (fun j hj => (k3 j hj).mono s₀) (fun j hj => (k3' j hj).mono s₀) fun p hp => ⟨?_, ?_, ?_, (hW p hp).2.2⟩
    · exact (TorsionUnique.torsSq_unique _ _ _ _ _ _ (k6 p (s₁ hp)) (htt p (s₂ hp)) (htt p (s₂ hp))).2.ne_zero
    · exact (TorsionUnique.torsSq_unique _ _ _ _ _ _ (k6' p (s₁ hp)) (htt' p (s₃ hp)) (htt' p (s₃ hp))).2.ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun e _ => (det_scale_ne_zero _).2 ((hG p (s₁ hp)).2.1 e)
  · obtain ⟨s, κ, r, r', hk, hr, hr', -, hκ⟩ := main p (s₁ hp) x h u hx
    refine ⟨s, κ, hk, ?_⟩
    rw [hκ, (TorsionUnique.torsSq_unique _ _ _ _ _ _ (k6 p (s₁ hp)) hr (htt p (s₂ hp))).1,
      (TorsionUnique.torsSq_unique _ _ _ _ _ _ (k6' p (s₁ hp)) hr' (htt' p (s₃ hp))).1]
end GlobalTheory.KeyKa.KaHol
