-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.mem_minimalPrimes_of_unique_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:44:00.311778+00:00
-- url     : https://prove2.me/submissions/75ee5007-2abb-4022-a051-23889d4e7853

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T)
    {J₀ W₀ : Ideal S} {Pa Ja Wa : Ideal T} (hW₀ : W₀ ∈ J₀.minimalPrimes) (hWa : Wa.IsPrime) (hJa : Ja ≤ Wa)
    (hc : Wa.comap ψ = W₀) (hJ : J₀ ≤ Ja.comap ψ) (hP : Pa ≤ Ja)
    (hu : ∀ Q : Ideal T, Q.IsPrime → Pa ≤ Q → Q.comap ψ = W₀ → Q = Wa) : Wa ∈ Ja.minimalPrimes := by
  refine ⟨⟨hWa, hJa⟩, fun Q hQ hQW => ?_⟩
  haveI := hQ.1
  have h1 : Q.comap ψ ≤ W₀ := hc ▸ Ideal.comap_mono hQW
  have h2 : W₀ ≤ Q.comap ψ :=
    hW₀.2 ⟨Ideal.comap_isPrime _ _, hJ.trans (Ideal.comap_mono hQ.2)⟩ h1
  exact (hu Q hQ.1 (hP.trans hQ.2) (le_antisymm h1 h2)).ge
end GlobalTheory.CompanionTheory.Ar.Num
