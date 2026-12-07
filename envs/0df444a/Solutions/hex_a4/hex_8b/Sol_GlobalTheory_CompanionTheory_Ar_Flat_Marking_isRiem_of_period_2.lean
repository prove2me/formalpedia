-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.Marking.isRiem_of_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:59:30.656328+00:00
-- url     : https://prove2.me/submissions/fc249661-baad-4039-9f9d-11f297e4e9b1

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
import Theorems.hex_1c.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_deriv_of_open
import Theorems.hex_71.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_isDerivAt0_frame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_hodgeGram_iff_period
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_T_hodge_gram_pullback_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Marking
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Marking
theorem _root_.solution {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) {ρ : ℝ} (e : FamExp C.t.G C.M (ball 0 ρ) C.ψ)
    (i : Fin FU.n) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) ρ) (hz1 : z ∈ punct n a 1)
    (P₀ : (FU.Di i).La →+ (Fin g → ℂ)) (hper : IsPeriod (FU.Di i) ty P₀) (hu : FU.u i P₀ = C.pt z ≫ C.k)
    (r : (Fin g → ℂ) → (Over.mk (spMap (C.ψ z)) ⟶ C.t.G)) (Wz : (Fin g → ℂ) → (Sp ℂ ⟶ C.tV.G.left))
    (hW : ∀ x, Wz x ≫ C.m₂.φ = (FU.ex i P₀ x).left ∧ Wz x ≫ C.m₁.φ = (r x).left)
    (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin C.g → ℂ))
    (hd : ∀ x v, IsDerivAt0 (fun x => (r x).left) x v ↔ IsDerivAt0 (fun x => (e.ex z x).left) (h x) v)
    (Hm₀ : Matrix (Fin g) (Fin g) ℂ) (Hm : Matrix (Fin C.g) (Fin C.g) ℂ) (hH₀ : Hm₀.IsHermitian)
    (him : ∀ x y, (hermForm Hm₀ (P₀ x) (P₀ y)).im = (FU.Di i).EF x y)
    (hf : ∀ x y, hermForm Hm (h x) (h y) = hermForm Hm₀ x y) : C.IsRiem z Hm := by
  intro m u v Γ hv
  let x : Fin m → Fin g → ℂ := fun c => h.symm (fun b => C.ψ z (u c b))
  have hx : ∀ c, h (x c) = fun b => C.ψ z (u c b) := fun c => h.apply_symm_apply _
  have hD : ∀ c, IsDerivAt0 (fun x => (r x).left) (x c) (v c).left := fun c => by
    rw [hd, hx, hv c]
    exact isDerivAt0_frame e hz (u c)
  haveI := C.j_open
  haveI : IsOpenImmersion C.m₁.φ := MorphismProperty.of_isPullback C.m₁.cart.1.flip ‹IsOpenImmersion C.j›
  have hD' : ∀ c, ∃ v' : Sp (DualNumber ℂ) ⟶ C.tV.G.left, v' ≫ C.m₁.φ = (v c).left ∧ IsDerivAt0 Wz (x c) v' :=
    fun c => deriv_of_open C.m₁.φ Wz (x c) _ (by
      have : (fun x => Wz x ≫ C.m₁.φ) = fun x => (r x).left := funext fun x => (hW x).2
      rw [this]; exact hD c)
  choose v' hv1 hv2 using hD'
  have hover : ∀ c, v' c ≫ C.tV.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ C.pt z := fun c => by
    rw [← cancel_mono C.j, Category.assoc, Category.assoc, ← C.m₁.cart.1.w, ← Category.assoc, hv1 c,
      (C.pt_eq z hz1).1]
    exact Over.w (v c)
  let vV : Fin m → (epsAt (C.pt z) ⟶ C.tV.G) := fun c => Over.homMk (v' c) (hover c)
  let vU : Fin m → (epsAt (FU.u i P₀) ⟶ Xo.univ.t.G) := fun c => Over.homMk (v' c ≫ C.m₂.φ) (by
    show (v' c ≫ C.m₂.φ) ≫ Xo.univ.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ FU.u i P₀
    rw [Category.assoc, C.m₂.cart.1.w, ← Category.assoc, hover c, hu, Category.assoc])
  have e1 := GlobalTheory.T.hodge_gram_pullback_iff E H _ _ C.t C.tV C.j C.m₁ (C.pt z) (spMap (C.ψ z)) m vV v Γ (C.pt_eq z hz1).1.symm
    (fun c => hv1 c)
  have e2 := GlobalTheory.T.hodge_gram_pullback_iff E H _ _ Xo.univ.t C.tV C.k C.m₂ (C.pt z) (FU.u i P₀) m vV vU Γ hu (fun c => rfl)
  have e3 := hodgeGram_iff_period E H D l Xo σ g ty FU i P₀ Hm₀ hper hH₀ him (FU.u i P₀) rfl m vU x Γ (fun c => by
    have := ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_comp_hom (hv2 c) C.m₂.φ
    have h2 : (fun x => Wz x ≫ C.m₂.φ) = fun x => (FU.ex i P₀ x).left := funext fun x => (hW x).1
    rw [h2] at this
    exact this)
  rw [← e1, e2, e3]
  refine forall₂_congr fun c d => ?_
  rw [← hf, hx, hx]
end GlobalTheory.CompanionTheory.Ar.Flat.Marking
