-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.one_add_pow_sub_one_valuation
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:19:34.487132+00:00
-- url     : https://prove2.me/submissions/40182256-d803-418b-8337-6f91566bf9b6

import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset

section
variable {R : Type} [CommRing R]

theorem aux_pow_exp (t : R) (n : ℕ) : ∃ c : R, (1 + t) ^ n = 1 + (n : R) * t + t ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (n : R) + t * c, ?_⟩
    rw [pow_succ, hc]; push_cast; ring

theorem aux_geom (t : R) (n : ℕ) : ∃ c : R, ∑ i ∈ range n, (1 + t) ^ i =
    (n : R) + ((∑ i ∈ range n, i : ℕ) : R) * t + t ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := aux_pow_exp t n
    refine ⟨c + d, ?_⟩
    rw [sum_range_succ, sum_range_succ, hc, hd]; push_cast; ring

theorem aux_sub_one (t : R) (n : ℕ) : (1 + t) ^ n = 1 + t * ∑ i ∈ range n, (1 + t) ^ i := by
  have h := mul_geom_sum (1 + t) n
  have e : (1 + t) - 1 = t := by ring
  rw [e] at h
  rw [h]; ring

variable [IsLocalRing R]

theorem aux_unit_add {u z : R} (hu : IsUnit u) (hz : ¬ IsUnit z) : IsUnit (u + z) := by
  by_contra h
  have h1 : u ∈ IsLocalRing.maximalIdeal R := by
    have a : u + z ∈ IsLocalRing.maximalIdeal R := h
    have b : z ∈ IsLocalRing.maximalIdeal R := hz
    have := Ideal.sub_mem _ a b
    simpa using this
  exact h1 hu

theorem aux_nonunit_mul {a b : R} (ha : ¬ IsUnit a) : ¬ IsUnit (a * b) :=
  fun h => ha (isUnit_of_mul_isUnit_left h)

theorem aux_prime_unit {ℓ : ℕ} (hl : ¬IsUnit (ℓ : R)) (hodd : Odd ℓ) (k : ℕ) {x : R}
    (hx : IsUnit x) : ∃ x' : R, IsUnit x' ∧ (1 + (ℓ : R) ^ (k + 1) * x) ^ ℓ = 1 + (ℓ : R) ^ (k + 2) * x' := by
  set y : R := (ℓ : R) ^ (k + 1) * x with hy
  obtain ⟨c, hc⟩ := aux_geom y ℓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ i ∈ range ℓ, i = ℓ * m := by
    obtain ⟨j, hj⟩ := hodd
    refine ⟨j, ?_⟩
    have h2 := sum_range_id_mul_two ℓ
    have e : ℓ - 1 = 2 * j := by omega
    rw [e] at h2
    have : (∑ i ∈ range ℓ, i) * 2 = (ℓ * j) * 2 := by rw [h2]; ring
    omega
  set z : R := (m : R) * y + (ℓ : R) ^ (2 * k + 1) * x ^ 2 * c with hz
  have hznu : ¬ IsUnit z := by
    have e : z = (ℓ : R) * ((m : R) * (ℓ : R) ^ k * x + (ℓ : R) ^ (2 * k) * x ^ 2 * c) := by
      rw [hz, hy]; ring
    rw [e]; exact aux_nonunit_mul hl
  have hsum : ∑ i ∈ range ℓ, (1 + y) ^ i = (ℓ : R) * (1 + z) := by
    rw [hc, hm, hz, hy]; push_cast; ring
  refine ⟨x * (1 + z), hx.mul (aux_unit_add isUnit_one hznu), ?_⟩
  rw [aux_sub_one, hsum, hy]; ring

theorem aux_prime_power {ℓ : ℕ} (hl : ¬IsUnit (ℓ : R)) (hodd : Odd ℓ) {x : R} (hx : IsUnit x) (a : ℕ) :
    ∃ x' : R, IsUnit x' ∧ (1 + (ℓ : R) * x) ^ (ℓ ^ a) = 1 + (ℓ : R) ^ (a + 1) * x' := by
  induction a with
  | zero => exact ⟨x, hx, by simp⟩
  | succ a ih =>
    obtain ⟨x', hx', e⟩ := ih
    obtain ⟨x'', hx'', e'⟩ := aux_prime_unit hl hodd a hx'
    exact ⟨x'', hx'', by rw [pow_succ, pow_mul, e, e']⟩

theorem aux_coprime {ℓ r : ℕ} (hl : ¬IsUnit (ℓ : R)) (hr : Nat.Coprime r ℓ) (k : ℕ) {x : R} (hx : IsUnit x) :
    ∃ x' : R, IsUnit x' ∧ (1 + (ℓ : R) ^ (k + 1) * x) ^ r = 1 + (ℓ : R) ^ (k + 1) * x' := by
  set y : R := (ℓ : R) ^ (k + 1) * x with hy
  have hru : IsUnit (r : R) := by
    by_contra h
    have hb := Nat.gcd_eq_gcd_ab r ℓ
    rw [Nat.Coprime.gcd_eq_one hr] at hb
    have hb' := congrArg (fun z : ℤ => (z : R)) hb
    push_cast at hb'
    have a : (r : R) ∈ IsLocalRing.maximalIdeal R := h
    have b : (ℓ : R) ∈ IsLocalRing.maximalIdeal R := hl
    have : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [hb']
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ a) (Ideal.mul_mem_right _ _ b)
    exact this isUnit_one
  obtain ⟨c, hc⟩ := aux_geom y r
  set z : R := ((∑ i ∈ range r, i : ℕ) : R) * y + y ^ 2 * c with hz
  have hznu : ¬ IsUnit z := by
    have e : z = (ℓ : R) * (((∑ i ∈ range r, i : ℕ) : R) * (ℓ : R) ^ k * x + (ℓ : R) ^ k * x * y * c) := by
      rw [hz, hy]; ring
    rw [e]; exact aux_nonunit_mul hl
  have hsum : ∑ i ∈ range r, (1 + y) ^ i = (r : R) + z := by rw [hc, hz]; ring
  refine ⟨x * ((r : R) + z), hx.mul (aux_unit_add hru hznu), ?_⟩
  rw [aux_sub_one, hsum, hy]; ring
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {R : Type} [CommRing R]
variable [IsLocalRing R]
theorem _root_.solution {ℓ : ℕ} (hp : ℓ.Prime) (h3 : 3 ≤ ℓ) (hl : ¬IsUnit (ℓ : R)) {x : R}
    (hx : IsUnit x) (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε : Rˣ, (1 + (ℓ : R) * x) ^ r - 1 = (ε : R) * (ℓ : R) ^ (1 + padicValNat ℓ r)  := by
  have hodd : Odd ℓ := hp.odd_of_ne_two (by omega)
  have hr0 : r ≠ 0 := by omega
  have : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨e, s, hs, hrs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr0 ℓ hp.ne_one
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hs (dvd_zero _)
  have hcop : Nat.Coprime s ℓ := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs))
  have hv : padicValNat ℓ r = e := by
    rw [hrs, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hs0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hs, add_zero]
  obtain ⟨x1, hx1, e1⟩ := aux_prime_power hl hodd hx e
  obtain ⟨x2, hx2, e2⟩ := aux_coprime hl hcop e hx1
  refine ⟨hx2.unit, ?_⟩
  rw [hv, IsUnit.unit_spec]
  conv_lhs => rw [hrs, pow_mul, e1, e2]
  rw [add_comm e 1, add_comm 1 e]; ring

