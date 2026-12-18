-- Prove2me | solution 1 for Gambini2026.cor_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:22:58.220968+00:00
-- url     : https://prove2.me/submissions/2e675b9c-4b17-4db3-810e-350f2d04971d

import Theorems.hex_ec.hex_92.Thm_Gambini2026_lem_polynomial
import Theorems.hex_d6.hex_31.Thm_Gambini2026_lem_dominance
import Mathlib.NumberTheory.ZetaValues

/-!
Gambini (2026), Corollary 4.4. Use only Lemmas 2.1 and 3.1 from the
mission. A lower bound on the finite coefficient support suffices here.
-/
open Gambini2026

private lemma even_nonzero (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    bernoulli k ≠ 0 := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst k
  have h := hasSum_zeta_nat (show m ≠ 0 by omega)
  have ht := h.summable.tsum_pos (fun i => by positivity) 1 (by simp)
  intro hB
  rw [h.tsum_eq, hB] at ht
  simp at ht

private lemma indices (p a n k : ℕ) (hp : 1 < p) (ha : 1 ≤ a) (hap : a ≤ p-1)
    (hk : 2 ≤ k) (hn : k+2 ≤ n) : HQAdmissible p a n k ∧ k < a*p^n := by
  have hpow : n-1 < p^(n-1) := Nat.lt_pow_self hp
  have hlarge : n-1 < a*p^(n-1) := hpow.trans_le (Nat.le_mul_of_pos_left _ ha)
  have hmid : a*p^(n-1) ≤ a*(p-1)*p^(n-1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have heq : a*p^n = a*(p-1)*p^(n-1) + a*p^(n-1) := by
    rw [← Nat.add_mul, ← Nat.mul_succ, show (p-1).succ = p by omega,
      Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold HQAdmissible
  omega

theorem solution (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (k : ℕ) (hk : 2 ≤ k) (hke : Even k)
    (_hres : res p k ≠ 0)
    (hne : padicValRat p (bernoulli k / k) ≠ padicValRat p (bernoulli (res p k))) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → a ≤ p - 1 → n₀ ≤ n →
      HQAdmissible p a n k ∧ ¬ HQPredicts p a n k := by
  obtain ⟨P, _, hP, _, _, he, _⟩ := lem_polynomial k (by omega)
  obtain ⟨h0,h1⟩ := he hke
  have hc : P.coeff 1 ≠ 0 := by
    rw [h1]
    exact div_ne_zero (neg_ne_zero.mpr (even_nonzero k hk hke))
      (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨b,hb⟩ := (P.support.finite_toSet.image
    (fun j => padicValRat p (P.coeff j))).bddBelow
  have hD (j : ℕ) (_hj : 1 < j) (h : P.coeff j ≠ 0) :
      -(-b) ≤ padicValRat p (P.coeff j) := by
    rw [neg_neg]
    exact hb ⟨j, Polynomial.mem_support_iff.mpr h, rfl⟩
  refine ⟨max (k+2) ((-b + padicValRat p (P.coeff 1)).toNat + 1), ?_⟩
  intro a n ha hap hn
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨had, hN⟩ := indices p a n k hp ha hap hk (by omega)
  refine ⟨had, ?_⟩
  have hpa : ¬ (p : ℤ) ∣ (a : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro hd
    have := Nat.le_of_dvd ha hd
    omega
  have hv := lem_dominance p P 1 (-b) a n
    (fun j hj => by rw [show j = 0 by omega]; exact h0) hc hD hpa (by omega)
  rw [Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_mul, hP _ hN, padicValRat.of_nat,
    h1, neg_div, padicValRat.neg] at hv
  simp only [Nat.cast_one, one_mul] at hv
  unfold HQPredicts
  rw [hv]
  exact fun h => hne (add_left_cancel h)

