-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.isMultiProjPrime_extTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:56:03.292839+00:00
-- url     : https://prove2.me/submissions/74ad9f68-8e09-42f8-8f40-ca7e345fb576

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_isPrime_extTo
import Theorems.hex_fc.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_isRelevant_extTo
import Theorems.hex_f8.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiProjPrime_iff_45652a79ccb6
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiProjPrime_iff_a67b98d88a86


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.ZpModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} (ι : K → Type) (p : Nat.Primes)
attribute [local instance] isLocalization_consts
variable {ι} {P : Ideal (MRing ι ℤ)}
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Num.ZpModel
theorem _root_.solution (hP : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiProjPrime P)
    (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) : IsMultiProjPrime (extTo (ZP p) P) := by
  obtain ⟨hp, ⟨S, hS, hspan⟩, hrel⟩ := hP
  refine (Objects.isMultiProjPrime_iff _).2 ⟨isPrime_extTo p hp hC,
    ⟨MvPolynomial.map (Int.castRingHom (ZP p)) '' S, ?_, ?_⟩, isRelevant_extTo p hp hC hrel⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha⟩ := hS f hf
    exact ⟨a, fun m hm k => ha m (MvPolynomial.support_map_subset _ _ hm) k⟩
  · rw [← Ideal.map_span, ← hspan]
    rfl
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
