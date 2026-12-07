-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.exists_marking
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:46:33.160162+00:00
-- url     : https://prove2.me/submissions/4060479a-b95a-4244-9edc-1aa955f3f107

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_59.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIffStatement
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalBundlePairingCompatiblePullback
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_1b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameFreeFiniteOrderRuleConstPeriodSpace
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_54.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PuncturedPolydiscOpenConnectedStatement
import Definitions.hex_e0.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExpHomBijectiveOfLocalInjStatement
import Definitions.hex_7b.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorLiftsOpenImmersionStatement
import Definitions.hex_6b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpDerivativeLieStatement
import Definitions.hex_a6.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeRankTwoGStatement
import Definitions.hex_da.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHolomorphicStatement
import Definitions.hex_e0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyUniformisationLocalPeriodStatement
import Definitions.hex_a8.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupPointsEquivCommonCoverStatement
import Definitions.hex_14.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMatrix
import Theorems.hex_23.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_punct_top
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_isHolTo_pt
import Theorems.hex_95.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_exists_index
import Theorems.hex_f6.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_isRiemannMatrix_unique
import Theorems.hex_66.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Marking_isHolTo_mono__3ea68d6e36f0
import Theorems.hex_67.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_local_marking
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2a.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isHolTo_pt
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_HolFibre_isHolTo_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open Marking
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (n a : ℕ) (C : BdryChart Xo σ n a) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo σ ty) (ρ : ℝ) (e : FamExp C.t.G C.M (ball 0 ρ) C.ψ), 0 < ρ → ρ ≤ 1 → ∃ (i : Fin FU.n) (Hf : (Fin n → ℂ) → Matrix (Fin C.g) (Fin C.g) ℂ), Module.finrank ℤ (FU.Di i).La = 2 * C.g ∧ (∀ z ∈ punct n a ρ, (Hf z).IsHermitian ∧ (∀ x : Fin C.g → ℂ, x ≠ 0 → 0 < (hermForm (Hf z) x x).re) ∧ C.IsRiem z (Hf z) ∧ ∀ (N : ℕ) (ζ : ℂˣ), 0 < N → ∀ x ∈ e.per z, ∀ x' ∈ e.per z, GlobalTheory.UU.CubWeil C.t.cub N (e.ex z ((N : ℂ)⁻¹ • x)) (e.ex z ((N : ℂ)⁻¹ • x')) (unitOn ζ) → (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((hermForm (Hf z) x x').im : ℂ) / N)) ∧ ∀ z₀ ∈ punct n a ρ, ∃ N : Set (Fin n → ℂ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ punct n a ρ ∧ ∃ P : (Fin n → ℂ) → ((FU.Di i).La →+ (Fin C.g → ℂ)), (∀ x, DifferentiableOn ℂ (fun z => P z x) N) ∧ ∀ z ∈ N, Function.Injective (P z) ∧ ((P z).range : Set (Fin C.g → ℂ)) = e.per z ∧ ∀ x y, (hermForm (Hf z) (P z x) (P z y)).im = (FU.Di i).EF x y := by
  intro E _ _ _ H D l Xo σ n a C g ty FU ρ e hρ0 hρ1
  obtain ⟨ho, hc, hne⟩ := punct_top n a ρ hρ0
  have hsub1 : punct n a ρ ⊆ punct n a 1 := fun b hb => ⟨ball_subset_ball hρ1 hb.1, hb.2⟩
  have hs : ∀ b ∈ punct n a ρ, (C.pt b ≫ C.k) ≫ Xo.s = spMap σ := fun b hb => by
    rw [Category.assoc]
    exact (C.pt_eq b (hsub1 hb)).2
  have hy : IsHolTo (punct n a ρ) (fun b => C.pt b ≫ C.k) :=
    GlobalTheory.HolFibre.isHolTo_comp (isHolTo_mono' (GlobalTheory.CompanionTheory.Ar.Flat.Marking.isHolTo_pt C) hsub1 ho) C.k
  obtain ⟨i, hi⟩ := exists_index FU ho hc hne hs hy
  have loc : ∀ z₀ ∈ punct n a ρ, ∃ N : Set (Fin n → ℂ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ punct n a ρ ∧
      ∃ P : (Fin n → ℂ) → ((FU.Di i).La →+ (Fin C.g → ℂ)), (∀ x, DifferentiableOn ℂ (fun z => P z x) N) ∧
      ∀ z ∈ N, Module.finrank ℤ (FU.Di i).La = 2 * C.g ∧ Function.Injective (P z) ∧
        ((P z).range : Set (Fin C.g → ℂ)) = e.per z ∧ ∃ Hm : Matrix (Fin C.g) (Fin C.g) ℂ, Good C e z Hm ∧
          ∀ x y, (hermForm Hm (P z x) (P z y)).im = (FU.Di i).EF x y := fun z₀ h => by
    obtain ⟨B', P₀, hB, hz, hsub, hP, hu⟩ := hi z₀ h
    exact ⟨B', hB, hz, hsub, local_marking C FU hρ1 e i P₀ hB hsub hP hu⟩
  have good : ∀ z ∈ punct n a ρ, ∃ Hm, Good C e z Hm := fun z hz => by
    obtain ⟨N, -, hzN, -, P, -, hP⟩ := loc z hz
    obtain ⟨-, -, -, Hm, hg, -⟩ := hP z hzN
    exact ⟨Hm, hg⟩
  choose! Hf hHf using good
  obtain ⟨z₁, hz₁⟩ := hne
  refine ⟨i, Hf, ?_, fun z hz => hHf z hz, fun z₀ hz₀ => ?_⟩
  · obtain ⟨N, -, hzN, -, P, -, hP⟩ := loc z₁ hz₁
    exact (hP z₁ hzN).1
  · obtain ⟨N, hN, hz, hsub, P, hPd, hP⟩ := loc z₀ hz₀
    refine ⟨N, hN, hz, hsub, P, hPd, fun z hzN => ?_⟩
    obtain ⟨-, hinj, hrange, Hm, hg, him⟩ := hP z hzN
    have e1 : Hm = Hf z := isRiemannMatrix_unique C z hg.2.2.1 (hHf z (hsub hzN)).2.2.1
    subst e1
    exact ⟨hinj, hrange, him⟩
end GlobalTheory.CompanionTheory.Ar.Flat
