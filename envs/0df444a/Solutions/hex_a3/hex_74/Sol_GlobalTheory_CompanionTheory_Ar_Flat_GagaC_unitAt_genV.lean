-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaC.unitAt_genV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:47.321257+00:00
-- url     : https://prove2.me/submissions/0034ce2d-8877-4f7f-ae7f-c357e5243a02

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_a6.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnLocal
import Definitions.hex_92.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtDivOfIsGenAt
import Definitions.hex_9d.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothAlgebraEqZeroOfVanishOpenStatement
import Definitions.hex_b1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticChartVanishingSectionStatement
import Definitions.hex_15.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitOfNonvanishingPointsStatement
import Definitions.hex_c7.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleFromUnitRatiosStatement
import Definitions.hex_57.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticChartUnitSectionStatement
import Definitions.hex_57.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OverlappingAnalyticChartsRatioStatement
import Definitions.hex_b4.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplex
import Theorems.hex_8a.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_genMap_germ
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.CompanionTheory.Ar.Flat.GagaC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaC
theorem _root_.solution {N : X.Opens} {q : X} (hq : genPt ξ ⤳ q) (hN : q ∈ N) (h : genPt ξ ∈ N) {v : Γ(X, N)}
    (hv : IsUnit v) : unitAt ξ ⟨q, hq⟩ (genV ξ N h v) := by
  obtain ⟨u, rfl⟩ := hv
  have e : genV ξ N h u * genV ξ N h (u⁻¹ : Γ(X, N)ˣ) = 1 := by rw [← map_mul]; simp
  refine ⟨left_ne_zero_of_mul_eq_one e, ⟨_, genMap_germ N hq hN h _⟩, ?_⟩
  rw [inv_eq_of_mul_eq_one_right e]
  exact ⟨_, genMap_germ N hq hN h _⟩
end GlobalTheory.CompanionTheory.Ar.Flat.GagaC
