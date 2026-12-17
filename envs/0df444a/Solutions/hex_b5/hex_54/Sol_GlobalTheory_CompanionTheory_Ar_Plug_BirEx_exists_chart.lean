-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.BirEx.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:04:59.240115+00:00
-- url     : https://prove2.me/submissions/52687032-bec2-412f-9724-0858605e60ea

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
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_AffineThickening_Lifts_zero_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_RigidGeneric_Pulls_zero_iff
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.BirEx
namespace GlobalTheory.CompanionTheory.Ar.Plug.BirEx
theorem _root_.solution {K : Type} {ι : K → Type} [∀ k, Finite (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (V : ValuationSubring Ω) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) :
    ∃ cc : (k : K) → ι k, (∀ k, y ⟨k, cc k⟩ ≠ 0) ∧ ∀ k i, y ⟨k, i⟩ / y ⟨k, cc k⟩ ∈ V := by
  have key : ∀ k, ∃ c : ι k, y ⟨k, c⟩ ≠ 0 ∧ ∀ i, y ⟨k, i⟩ / y ⟨k, c⟩ ∈ V := fun k => by
    obtain ⟨i₀, hi₀⟩ := hy k
    haveI : Nonempty (ι k) := ⟨i₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun i => V.valuation (y ⟨k, i⟩)
    have hc0 : y ⟨k, c⟩ ≠ 0 := fun e => by
      have := hc i₀
      rw [e, map_zero] at this
      exact hi₀ ((V.valuation).zero_iff.1 (le_zero_iff.1 this))
    refine ⟨c, hc0, fun i => ?_⟩
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hc i) zero_le'
  choose cc h1 h2 using key
  exact ⟨cc, h1, h2⟩
end GlobalTheory.CompanionTheory.Ar.Plug.BirEx
