-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.BirEx.surjective_of_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:35.226488+00:00
-- url     : https://prove2.me/submissions/8d376bf8-4720-47ae-8f2a-0889578a6af3

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_ee.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameRelayStatement
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_07.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsEquivOfGivenStatement
import Definitions.hex_03.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentity
import Definitions.hex_75.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrame
import Definitions.hex_41.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsRootModelRelayStatement
import Definitions.hex_6a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSections
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.BirEx
namespace GlobalTheory.CompanionTheory.Ar.Plug.BirEx
theorem _root_.solution {K L : Type} [Field K] [Field L] (f : K →+* L)
    (h : letI := f.toAlgebra; Module.finrank K L = 1) : Function.Surjective f := by
  letI := f.toAlgebra
  intro w
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).1 h w
  exact ⟨a, by rw [← ha, Algebra.smul_def, mul_one]; rfl⟩
end GlobalTheory.CompanionTheory.Ar.Plug.BirEx
