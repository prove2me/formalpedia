-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HTL.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:36:32.306278+00:00
-- url     : https://prove2.me/submissions/bf6f6631-a988-4998-a0a7-dfe606dab042

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeLowerStatement
import Definitions.hex_9a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeUpperStatement
import Definitions.hex_d2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointHTOfFarguesHodgeTateStatement
import Definitions.hex_5a.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHoldsStatement
import Definitions.hex_f8.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentGeneratorsStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_1c.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualActionCompatStatement
import Definitions.hex_16.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentIntegralOverRingStatement
import Definitions.hex_86.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentResidueIntegralityStatement
import Definitions.hex_9c.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentReductionAtPStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles Module GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTL
namespace GlobalTheory.CompanionTheory.Ar.Flat.HTL
theorem _root_.solution (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    (E : Type) [Field E] [NumberField E] (σ : E →+* K) (a : 𝓞 E) : σ (a : E) ∈ (algebraMap A K).range := by
  have h : IsIntegral ℤ (σ (a : E)) := map_isIntegral_int σ (RingOfIntegers.isIntegral_coe a)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K)).1 (h.tower_top (A := A))
  exact ⟨y, hy⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HTL
