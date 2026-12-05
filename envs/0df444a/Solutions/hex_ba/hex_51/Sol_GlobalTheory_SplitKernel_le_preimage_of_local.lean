-- Prove2me | solution 1 for GlobalTheory.SplitKernel.le_preimage_of_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:22.131952+00:00
-- url     : https://prove2.me/submissions/34ab1651-260c-4719-a57a-dc97ff351f39

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_59.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_left
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitKernel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem solution (C : Chart G) {P P₀ : Type} [CommRing P] [IsLocalRing P] [Algebra V P] [CommRing P₀]
    [Nontrivial P₀] [Algebra V P₀] (q : P →ₐ[V] P₀) (hq : Function.Surjective q) (y : sp P ⟶ G)
    (h₀ : Γ(G.left, C.U) →ₐ[V] P₀) (hy : spMap q ≫ y = pt C h₀) : ⊤ ≤ y.left ⁻¹ᵁ C.U := by
  intro p _
  obtain ⟨M, hM⟩ := Ideal.exists_maximal P₀
  let p₀ : ↥(Spec (CommRingCat.of P₀)) := (⟨M, hM.isPrime⟩ : PrimeSpectrum P₀)
  have hp : (Spec.map (CommRingCat.ofHom q.toRingHom)).base p₀ = closedPoint P := by
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q.toRingHom hq)
  have e := congrArg (fun y : sp P₀ ⟶ G => y.left.base p₀) hy
  simp only [Over.comp_left, spMap_left, pt_left, Scheme.Hom.comp_apply] at e
  have hc : y.left (closedPoint P) ∈ C.U := by
    rw [← hp, e]
    exact C.hU.range_fromSpec.subset (Set.mem_range_self _)
  have hsp : (p : PrimeSpectrum P) ⤳ closedPoint P :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (IsLocalRing.le_maximalIdeal (p : PrimeSpectrum P).isPrime.ne_top)
  exact hsp.mem_open (y.left ⁻¹ᵁ C.U).isOpen hc
