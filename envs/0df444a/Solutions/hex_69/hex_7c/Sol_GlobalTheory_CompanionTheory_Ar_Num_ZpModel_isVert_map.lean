-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.isVert_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:35.170619+00:00
-- url     : https://prove2.me/submissions/201d7a30-3f41-4883-8e75-000cf831343c

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_dd.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_mem_of_map_mem
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_67.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_mem_of_map_mem_a8a861175ce6
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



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
theorem _root_.solution {σ : Type} {S : Finset Nat.Primes} {T : LocPair ι ℤ σ} (hP : P.IsPrime)
    (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) (hT : T.IsVertOff P S) :
    (T.map (Int.castRingHom (ZP p))).IsVert (extTo (ZP p) P) ((p : ℕ) : ZP p) := by
  intro i
  obtain ⟨⟨bf, bg, hbf, hbg, hb⟩, hf, hg, hu⟩ := hT i
  have hhom : ∀ {f : MRing ι ℤ} {b : K → ℕ}, IsMultiHomog f b →
      IsMultiHomog (MvPolynomial.map (Int.castRingHom (ZP p)) f) b := by
    intro f b h d hd
    refine h fun h0 => hd ?_
    rw [coeff_map, h0, map_zero]
  refine IsVerticalDivisor.of_unit_off_special ⟨bf, bg, hhom hbf, hhom hbg, hb⟩
    (fun h => hf (mem_of_map_mem p hP hC h)) (fun h => hg (mem_of_map_mem p hP hC h)) ?_
  intro W' hW' hPW' hrel hpW'
  have hWp : (W'.comap (MvPolynomial.map (Int.castRingHom (ZP p)))).IsPrime := Ideal.comap_isPrime _ _
  have hPW : P ≤ W'.comap (MvPolynomial.map (Int.castRingHom (ZP p))) :=
    fun x hx => hPW' (Ideal.mem_map_of_mem _ hx)
  have hrelW : IsRelevant (W'.comap (MvPolynomial.map (Int.castRingHom (ZP p)))) := by
    intro k
    obtain ⟨j, hj⟩ := hrel k
    refine ⟨j, fun h => hj ?_⟩
    have h' : MvPolynomial.map (Int.castRingHom (ZP p)) (X ⟨k, j⟩ : MRing ι ℤ) ∈ W' := h
    rwa [map_X] at h'
  have hoff : ∀ q ∈ S, (C ((q : ℕ) : ℤ) : MRing ι ℤ) ∉
      W'.comap (MvPolynomial.map (Int.castRingHom (ZP p))) := by
    intro q _ hq
    have hq' : MvPolynomial.map (Int.castRingHom (ZP p)) (C ((q : ℕ) : ℤ) : MRing ι ℤ) ∈ W' := hq
    rw [map_C] at hq'
    by_cases hd : ((q : ℕ) : ℤ) ∈ Ideal.span {((p : ℕ) : ℤ)}
    · have hdvd : (p : ℕ) ∣ (q : ℕ) := by
        exact_mod_cast Ideal.mem_span_singleton.1 hd
      have hpq : (p : ℕ) = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq p.2 q.2).1 hdvd
      have e1 : Int.castRingHom (ZP p) ((q : ℕ) : ℤ) = (((q : ℕ) : ℕ) : ZP p) := by simp
      have e2 : (((q : ℕ) : ℕ) : ZP p) = (((p : ℕ) : ℕ) : ZP p) :=
        congrArg (fun n : ℕ => (n : ZP p)) hpq.symm
      apply hpW'
      rw [← e2, ← e1]
      exact hq'
    · have hunit : IsUnit (algebraMap ℤ (ZP p) ((q : ℕ) : ℤ)) :=
        IsLocalization.map_units (ZP p) (⟨((q : ℕ) : ℤ), hd⟩ : (Ideal.span {((p : ℕ) : ℤ)}).primeCompl)
      have e : Int.castRingHom (ZP p) ((q : ℕ) : ℤ) = algebraMap ℤ (ZP p) ((q : ℕ) : ℤ) := by simp
      rw [e] at hq'
      exact hW'.ne_top (Ideal.eq_top_of_isUnit_mem _ hq' (hunit.map C))
  obtain ⟨u, v, huW, hvW, huv⟩ := hu _ hWp hPW hrelW hoff
  refine ⟨MvPolynomial.map (Int.castRingHom (ZP p)) u, MvPolynomial.map (Int.castRingHom (ZP p)) v,
    huW, hvW, ?_⟩
  have h := Ideal.mem_map_of_mem (MvPolynomial.map (Int.castRingHom (ZP p))) huv
  rw [map_sub, map_mul, map_mul] at h
  exact h
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
