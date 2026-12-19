-- Prove2me | solution 1 for RootFieldNumerics.Ref.mem_ptsOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T03:15:14.332587+00:00
-- url     : https://prove2.me/submissions/ef1c2c8f-5ede-42e0-ac51-8cf455f282e2

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_71.hex_94.Def_Development_WeilBound_CoreStatements_FlagImmersions_GeoNumOneLinear
import Definitions.hex_15.hex_d0.Def_Development_WeilBound_CoreStatements_FlagImmersions_InvNatCastMem
import Definitions.hex_15.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsResDegree
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Definitions.hex_b2.hex_87.Def_Development_WeilBound_CoreStatements_FlagImmersions_VertCloseStep
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_4a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM1NefStatement
import Definitions.hex_b1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPullbackCompatibleStatement
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_72.hex_c8.Def_Development_WeilBound_CoreStatements_FlagImmersions_GlobalModelRealTowerSmooth
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Chg Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Top
namespace RootFieldNumerics.Ref
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) : z ∈ Small.ptsOver ℂ P :=
  ⟨hz.1, fun f hf => by
    have := hz.2 f hf
    rwa [MvPolynomial.eval_map, ← algebraMap_int_eq, ← aeval_def] at this⟩
end RootFieldNumerics.Ref
