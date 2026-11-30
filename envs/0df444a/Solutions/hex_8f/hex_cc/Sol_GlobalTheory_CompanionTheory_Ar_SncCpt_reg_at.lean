-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncCpt.reg_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:27:27.66052+00:00
-- url     : https://prove2.me/submissions/e211fb9b-e56a-480f-914d-8fdccefababe

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_5a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRingStatement
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_8e.hex_6f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_AnChart
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_d1.hex_1f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocA
import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_db.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterMinor
import Definitions.hex_56.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RationalRelationInChartIdealStatement
import Definitions.hex_d5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartIdealLocalizationMapStatement
import Definitions.hex_6b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementFormStatement
import Definitions.hex_65.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerDifferentialsSpanLocalStatement
import Definitions.hex_a1.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalChartCoordsStatement
import Definitions.hex_37.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTorusTranslatesCoverStatement
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBis
import Definitions.hex_69.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncCharts
import Theorems.hex_d3.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_proj_rep
import Theorems.hex_b6.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_rep_mem
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_sameOrbit_of_proj_eq
import Theorems.hex_b3.hex_f5.Thm_GlobalTheory_T_snc_resolution_regular_local_ring
import Theorems.hex_ac.hex_cf.Thm_ReciprocityTheory_AnForm_R_affCoord_eq_of_sameOrbit
import Theorems.hex_9f.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_pC
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_iff_conePts_pC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncCpt
namespace GlobalTheory.CompanionTheory.Ar.SncCpt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, J k) → Ω) (n : ℕ) (bd : Ideal (MRing J)), IsArithVar (mCoordIdeal y) (n + 1) → Cmp.IsSncModel y n bd →
    ∀ (c : (k : K) → J k) (w : (Σ k, J k) → ℂ), w ∈ mcPts (mCoordIdeal y) → (∀ k, w ⟨k, c k⟩ ≠ 0) →
    IsRegularLocalRing (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c)
        (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))) ∧
    ringKrullDim (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c)
      (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))) = n := by
  intro K _ J _ Ω _ _ y n bd hA hS c w hw hwc
  have hPh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal y)) := isMultiHomogIdeal_pC hA.2.1.2.1
  have hwc' : w ∈ ReciprocityTheory.AnForm.R.conePts (pC (mCoordIdeal y)) := (mem_mcPts_iff_conePts_pC _ _).1 hw
  let x : Cmp.SncRes.Pts (pC (mCoordIdeal y)) := ⟨Cmp.SncRes.proj w, w, hwc', rfl⟩
  have hso : ReciprocityTheory.AnForm.R.SameOrbit (Cmp.SncRes.rep x) w :=
    Cmp.SncRes.sameOrbit_of_proj_eq (Cmp.SncRes.rep_mem x).1 hwc'.1 (Cmp.SncRes.proj_rep x)
  have hco : Cmp.SncRes.coord (pC (mCoordIdeal y)) c x = ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w) := by
    unfold Cmp.SncRes.coord
    rw [ReciprocityTheory.AnForm.R.affCoord_eq_of_sameOrbit c hso]
  have hx : x ∈ Cmp.SncRes.src (pC (mCoordIdeal y)) c := by
    intro k
    obtain ⟨d, hd, he⟩ := hso
    rw [show Cmp.SncRes.rep x ⟨k, c k⟩ = d k * w ⟨k, c k⟩ from congrFun he _]
    exact mul_ne_zero (hd k) (hwc k)
  have := GlobalTheory.T.snc_resolution_regular_local_ring K J Ω y n bd hA hS c x hx
  rwa [hco] at this
end GlobalTheory.CompanionTheory.Ar.SncCpt
