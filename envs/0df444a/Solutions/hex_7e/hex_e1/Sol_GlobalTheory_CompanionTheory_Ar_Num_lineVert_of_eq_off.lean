-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.lineVert_of_eq_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:54:50.760524+00:00
-- url     : https://prove2.me/submissions/acab1bd1-e907-41e0-b613-d3379fe47bcc

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
import Definitions.hex_79.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeLatticePrimeScaling
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_mem_of_homog
import Theorems.hex_3d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_chart_pair
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω), IsMultiProjPrime (pointIdeal ℤ y) → ∀ (S : Finset Nat.Primes) (b b' : K → ℤ) (s : Ω), s ≠ 0 → (∀ c, segreVec y c ≠ 0 → (∀ t ∈ degLat ℤ y b c, ∃ n : ℕ, ∃ t' ∈ degLat ℤ y b' c, ((∏ p ∈ S, (p : ℕ) : ℕ) : Ω) ^ n * t = s * t') ∧ ∀ t' ∈ degLat ℤ y b' c, ∃ n : ℕ, ∃ t ∈ degLat ℤ y b c, ((∏ p ∈ S, (p : ℕ) : ℕ) : Ω) ^ n * (s * t') = t) → IsHorizontal (pointIdeal ℤ y) → ∃ f g : MRing ι ℤ, (⟨fun _ => b, fun _ => b', fun _ => f, fun _ => g⟩ : LocPair ι ℤ Unit).IsVertOff (pointIdeal ℤ y) S ∧ aeval y f = s * aeval y g := by
  intro K _ _ ι _ Ω _ y hP S b b' s hs hch hhor
  set m : ℕ := ∏ p ∈ S, (p : ℕ) with hm
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.2.ne_zero
  have hmP : (C (m : ℤ) : MRing ι ℤ) ∉ pointIdeal ℤ y := by
    intro h
    have h' : (m : ℤ) ∈ (pointIdeal ℤ y).comap (C : ℤ →+* MRing ι ℤ) := h
    rw [show (pointIdeal ℤ y).comap (C : ℤ →+* MRing ι ℤ) = ⊥ from hhor, Ideal.mem_bot] at h'
    exact hm0 (by exact_mod_cast h')
  have hseg : ∀ c : ∀ k, ι k, (∀ k, (X ⟨k, c k⟩ : MRing ι ℤ) ∉ pointIdeal ℤ y) →
      segreVec y c ≠ 0 := by
    intro c hc
    refine Finset.prod_ne_zero_iff.mpr fun k _ h0 => hc k ?_
    exact lineVert_mem_of_homog y (isWeightedHomogeneous_X ℤ (blockWeight ι) ⟨k, c k⟩) (by simpa using h0)
  choose c₀ hc₀ using hP.relevant
  obtain ⟨U₀, V₀, dU₀, dV₀, hU₀, hV₀, hd₀, hv₀, hW₀⟩ :=
    lineVert_chart_pair y m b b' s hs c₀ (hseg c₀ hc₀) (hch c₀ (hseg c₀ hc₀)).1 (hch c₀ (hseg c₀ hc₀)).2
  have hUV := hW₀ (pointIdeal ℤ y) hP.isPrime le_rfl hc₀ hmP
  refine ⟨V₀, U₀, ?_, hv₀.symm⟩
  intro i
  refine ⟨⟨dV₀, dU₀, hV₀, hU₀, ?_⟩, hUV.2, hUV.1, ?_⟩
  · funext k
    exact hd₀ k
  · intro W hWp hPW hWr hWS
    choose c hc using hWr
    have hcP : ∀ k, (X ⟨k, c k⟩ : MRing ι ℤ) ∉ pointIdeal ℤ y := fun k h => hc k (hPW h)
    have hmW : (C (m : ℤ) : MRing ι ℤ) ∉ W := by
      intro h
      have h' : (∏ p ∈ S, (C (((p : ℕ) : ℤ)) : MRing ι ℤ)) ∈ W := by
        rw [← map_prod]
        convert h using 2
        rw [hm]
        push_cast
        rfl
      obtain ⟨p, hp, hpW⟩ := Ideal.IsPrime.prod_mem_iff.mp h'
      exact hWS p hp hpW
    obtain ⟨U, V, dU, dV, hU, hV, hd, hv, hW⟩ :=
      lineVert_chart_pair y m b b' s hs c (hseg c hcP) (hch c (hseg c hcP)).1 (hch c (hseg c hcP)).2
    have hUV' := hW W hWp hPW hc hmW
    refine ⟨U, V, hUV'.1, hUV'.2, ?_⟩
    apply lineVert_mem_of_homog y (b := dU + dV₀)
    · have a₁ := IsWeightedHomogeneous.mul hU hV₀
      have a₂ := IsWeightedHomogeneous.mul hV hU₀
      have e₂ : dV + dU₀ = dU + dV₀ := by
        funext k
        have h1 := hd k
        have h2 := hd₀ k
        simp only [Pi.add_apply]
        omega
      rw [e₂] at a₂
      exact (weightedHomogeneousSubmodule ℤ (blockWeight ι) _).sub_mem a₁ a₂
    · simp only [map_sub, map_mul]
      rw [← hv, ← hv₀]
      ring
end GlobalTheory.CompanionTheory.Ar.Num
