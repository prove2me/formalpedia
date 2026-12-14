-- Prove2me | solution 1 for CharPSComp.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:08:39.850451+00:00
-- url     : https://prove2.me/submissions/1deb95a1-88a1-4683-b755-d1c7387f07e0

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

open CharPSComp

theorem P2M_b913a1a5_sum_pow {S ι : Type*} [CommSemiring S] {p : ℕ} (hp : p.Prime) (n : ℕ)
    (s : Finset ι) (f : ι → S) :
    ∃ r : S, (∑ i ∈ s, f i) ^ p ^ n = ∑ i ∈ s, f i ^ p ^ n + (p : S) * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [zero_pow (pow_ne_zero n hp.ne_zero)]
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := exists_add_pow_prime_pow_eq hp (f a) (∑ i ∈ s, f i) n
    refine ⟨r + f a * (∑ i ∈ s, f i) * r', ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr', hr]
    ring

theorem solution {R : Type*} [CommRing R] (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    (hpe : ((p ^ e : ℕ) : R) = 0) :
    (∀ a b : R, (a + (p : R) * b) ^ (p ^ (e - 1)) = a ^ (p ^ (e - 1))) ∧
      ∀ (t : ℕ) (v : R[X]),
        (v ^ (p ^ (e - 1))) ^ (p ^ t) = (expand R (p ^ t) (Phi (p ^ t) v)) ^ (p ^ (e - 1)) := by
  have hp : p.Prime := Fact.out
  have key : ∀ {S : Type _} [CommRing S], ((p ^ e : ℕ) : S) = 0 → ∀ x y : S, (p : S) ∣ x - y →
      x ^ (p ^ (e - 1)) = y ^ (p ^ (e - 1)) := by
    intro S _ hS x y hxy
    have h1 := dvd_sub_pow_of_dvd_sub hxy (e - 1)
    have h2 : ((p : S) ^ (e - 1 + 1)) = 0 := by
      rw [Nat.sub_add_cancel he, ← Nat.cast_pow]; exact hS
    rw [h2, zero_dvd_iff, sub_eq_zero] at h1
    exact h1
  refine ⟨fun a b => key hpe _ _ ⟨b, by ring⟩, fun t v => ?_⟩
  have hfrob : ∃ r : R[X], v ^ (p ^ t) = expand R (p ^ t) (Phi (p ^ t) v) + (p : R[X]) * r := by
    obtain ⟨r, hr⟩ := P2M_b913a1a5_sum_pow hp t (Finset.range (v.natDegree + 1))
      (fun i => C (v.coeff i) * X ^ i)
    refine ⟨r, ?_⟩
    conv_lhs => rw [v.as_sum_range_C_mul_X_pow]
    rw [hr, Phi, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, expand_C, map_pow (expand R (p ^ t)) X i, expand_X, mul_pow, C_pow,
      ← pow_mul, ← pow_mul, mul_comm i]
  obtain ⟨r, hr⟩ := hfrob
  have hpe' : ((p ^ e : ℕ) : R[X]) = 0 := by
    rw [← Polynomial.C_eq_natCast, hpe, map_zero]
  rw [← pow_mul, mul_comm, pow_mul]
  exact key hpe' _ _ ⟨r, by rw [hr]; ring⟩
