-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Marking.family_hol
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:57.799792+00:00
-- url     : https://prove2.me/submissions/603e5d2b-ee9b-480b-a8bc-d25a4f06c522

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
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Marking_isHolTo_pt
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FiniteOrderConst_isHolTo_of_eqOn
import Theorems.hex_5e.hex_1c.Thm_GlobalTheory_HolFibre_isHolTo_of_isPullback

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
theorem solution {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) {B' : Set (Fin n → ℂ)}
    (P₀ : (Fin n → ℂ) → ((FU.Di i).La →+ (Fin g → ℂ))) (hB : IsOpen B') (hsub : B' ⊆ punct n a 1)
    (hP : IsHolPeriods (FU.Di i) ty B' P₀) (Wt : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ C.tV.G.left))
    (hW : ∀ b ∈ B', ∀ x, Wt b x ≫ C.tV.G.hom = C.pt b ∧ Wt b x ≫ C.m₂.φ = (FU.ex i (P₀ b) x).left) :
    IsHolTo (B' ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => Wt bz.1 bz.2) := by
  refine GlobalTheory.HolFibre.isHolTo_of_isPullback C.m₂.cart.1 ?_ ?_
  · exact GlobalTheory.FiniteOrderConst.isHolTo_of_eqOn (FU.hol i n B' P₀ hB hP).2 fun bz hb => (hW _ hb.1 _).2
  · have h1 : IsHolTo (B' ×ˢ (Set.univ : Set (Fin g → ℂ)))
        (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => C.pt bz.1) := by
      intro U f
      have h0 := isHolTo_pt C U f
      have hs : {b ∈ B' | ⊤ ≤ C.pt b ⁻¹ᵁ U} = B' ∩ {b ∈ punct n a 1 | ⊤ ≤ C.pt b ⁻¹ᵁ U} := by
        ext b
        exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      have ho : IsOpen {b ∈ B' | ⊤ ≤ C.pt b ⁻¹ᵁ U} := hs ▸ hB.inter h0.1
      have hq : {bz ∈ B' ×ˢ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ C.pt bz.1 ⁻¹ᵁ U} =
          Prod.fst ⁻¹' {b ∈ B' | ⊤ ≤ C.pt b ⁻¹ᵁ U} := by
        ext bz
        simp
      refine ⟨by rw [hq]; exact ho.preimage continuous_fst, ?_⟩
      have hd : DifferentiableOn ℂ (fun b => valAt' (C.pt b) U f) {b ∈ B' | ⊤ ≤ C.pt b ⁻¹ᵁ U} :=
        h0.2.mono fun b hb => ⟨hsub hb.1, hb.2⟩
      rw [hq]
      exact hd.comp differentiableOn_fst fun _ h => h
    exact GlobalTheory.FiniteOrderConst.isHolTo_of_eqOn h1 fun bz hb => (hW _ hb.1 _).1
