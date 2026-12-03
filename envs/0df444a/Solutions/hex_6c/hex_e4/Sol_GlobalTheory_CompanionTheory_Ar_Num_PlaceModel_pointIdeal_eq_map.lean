-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.pointIdeal_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:30:01.492784+00:00
-- url     : https://prove2.me/submissions/ceeabf30-990f-42a4-b989-60ef6e846485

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
variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] (m : Ideal A) [m.IsPrime]
  [IsLocalization.AtPrime O m]
include m
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution [Algebra A Ω] [Algebra O Ω] [IsScalarTower A O Ω] :
    pointIdeal O y = (pointIdeal A y : Ideal (MRing ι A)).map (MvPolynomial.map (algebraMap A O)) := by
  refine le_antisymm (fun g hg => ?_) (Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (map_mem_iff.2 hf))
  haveI : IsLocalization (m.primeCompl.map (C : A →+* MRing ι A)) (MRing ι O) :=
    MvPolynomial.isLocalization _ _
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.surj (m.primeCompl.map (C : A →+* MRing ι A)) g
  have hs' : g * MvPolynomial.map (algebraMap A O) (s : MRing ι A) =
      MvPolynomial.map (algebraMap A O) f := hs
  have hf : f ∈ pointIdeal A y :=
    map_mem_iff.1 (by rw [← hs']; exact Ideal.mul_mem_right _ _ hg)
  have hu : IsUnit (MvPolynomial.map (algebraMap A O) (s : MRing ι A)) :=
    IsLocalization.map_units (MRing ι O) s
  exact (Ideal.mul_unit_mem_iff_mem _ hu).1 (by rw [hs']; exact Ideal.mem_map_of_mem _ hf)
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
