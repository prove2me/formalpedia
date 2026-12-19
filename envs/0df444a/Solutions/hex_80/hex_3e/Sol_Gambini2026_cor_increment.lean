-- Prove2me | solution 1 for Gambini2026.cor_increment
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:34:34.780366+00:00
-- url     : https://prove2.me/submissions/fd005109-e4ca-4f53-bd39-6e79d3c059f7

import Theorems.hex_d6.hex_31.Thm_Gambini2026_lem_dominance
import Theorems.hex_ec.hex_92.Thm_Gambini2026_lem_polynomial
import Mathlib
open Gambini2026

private theorem B (m : ℕ) (he : Even m) (hm : 2 ≤ m) : bernoulli m ≠ 0 := by
  obtain ⟨n, rfl⟩ := he
  rw [← two_mul]
  intro hz
  have hn : n ≠ 0 := by omega
  apply riemannZeta_ne_zero_of_one_le_re (s := 2 * (n : ℂ))
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    exact_mod_cast (show 1 ≤ 2*n by omega)
  · rw [riemannZeta_two_mul_nat hn,hz]
    simp

theorem solution (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → ¬ p ∣ a → n₀ ≤ n →
      padicValNat p (Nat.stirlingFirst (a * p ^ (n + 1)) (a * p ^ (n + 1) - k)) =
        padicValNat p (Nat.stirlingFirst (a * p ^ n) (a * p ^ n - k)) + rk k := by
  obtain ⟨P, _, evalP, _, _, pe, po⟩ := lem_polynomial k (by omega)
  have base : (∀ j < rk k, P.coeff j = 0) ∧ P.coeff (rk k) ≠ 0 := by
    rcases Nat.even_or_odd k with h | h
    · rw [rk, if_pos h, (pe h).2]
      exact ⟨fun j hj => by rw [show j = 0 by omega, (pe h).1],
        div_ne_zero (neg_ne_zero.mpr (B k h hk)) (by positivity)⟩
    · have h3 : 3 ≤ k := by obtain ⟨t, ht⟩ := h; omega
      obtain ⟨h0,h1,h2⟩ := po h h3
      have hne : ¬ Even k := by
        rintro ⟨s, hs⟩
        obtain ⟨t, ht⟩ := h
        omega
      rw [rk, if_neg hne, h2]
      constructor
      · intro j hj
        interval_cases j <;> assumption
      · have he : Even (k - 1) := by obtain ⟨t, ht⟩ := h; exact ⟨t, by omega⟩
        have hq : (1:ℚ) < k := by exact_mod_cast (show 1 < k by omega)
        exact div_ne_zero (mul_ne_zero (by positivity) (B (k-1) he (by omega)))
          (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hq.ne'))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image P.support (fun j => padicValRat p (P.coeff j))
    ⟨rk k, Polynomial.mem_support_iff.mpr base.2⟩
  let D := -padicValRat p (P.coeff i)
  have bd : ∀ j, rk k < j → P.coeff j ≠ 0 → -D ≤ padicValRat p (P.coeff j) := by
    intro j _ hj
    simpa [D] using hi j (Polynomial.mem_support_iff.mpr hj)
  let c := padicValRat p (P.coeff (rk k))
  refine ⟨max k ((D+c).toNat + 1), ?_⟩
  intro a n ha hpa hn
  have aux (m : ℕ) (hm : n ≤ m) :
      (padicValNat p (Nat.stirlingFirst (a*p^m) (a*p^m-k)) : ℤ) = (rk k : ℤ)*m+c := by
    have hw : k < a*p^m := calc
      k ≤ m := by omega
      _ < 2^m := Nat.lt_two_pow_self
      _ ≤ p^m := Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le m
      _ ≤ a*p^m := Nat.le_mul_of_pos_left _ ha
    have hh := lem_dominance p P (rk k) D (a:ℤ) m base.1 base.2 bd
      (by exact_mod_cast hpa) (by change D + c < (m:ℤ); omega)
    rw [Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_mul, evalP _ hw] at hh
    simpa only [padicValRat.of_nat] using hh
  have h₁ := aux n le_rfl
  have h₂ := aux (n+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h₂
  omega
