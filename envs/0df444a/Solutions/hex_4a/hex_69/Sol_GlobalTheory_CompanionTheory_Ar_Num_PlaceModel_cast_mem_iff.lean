-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.cast_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T01:29:55.389461+00:00
-- url     : https://prove2.me/submissions/6576b924-4075-483a-a8d9-bec14fb237b4

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace
import Theorems.hex_29.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlaceModel_map_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution [Fintype K] [∀ k, Fintype (ι k)] {O : Type} [CommRing O] [Algebra O Ω]
    {f : MRing ι ℤ} :
    MvPolynomial.map (Int.castRingHom O) f ∈ pointIdeal O y ↔ f ∈ mCoordIdeal y := by
  have h : algebraMap ℤ O = Int.castRingHom O := RingHom.ext_int _ _
  rw [← h, map_mem_iff]
  rfl
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
