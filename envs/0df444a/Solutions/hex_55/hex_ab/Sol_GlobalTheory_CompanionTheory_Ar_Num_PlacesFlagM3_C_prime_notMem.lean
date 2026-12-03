-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.C_prime_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T03:49:20.215876+00:00
-- url     : https://prove2.me/submissions/c4e3a1e9-a74f-4b5c-9451-c667fdc41dc7

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution (hh : IsHorizontal (mCoordIdeal y)) (p : Nat.Primes) :
    (C ((p : ℕ) : ℤ) : MvPolynomial (Σ k, ι k) ℤ) ∉ mCoordIdeal y := by
  intro h
  have h' : ((p : ℕ) : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MvPolynomial (Σ k, ι k) ℤ) := h
  have hb : (mCoordIdeal y).comap (C : ℤ →+* MvPolynomial (Σ k, ι k) ℤ) = ⊥ := hh
  rw [hb, Ideal.mem_bot] at h'
  exact p.2.ne_zero (by exact_mod_cast h')
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
