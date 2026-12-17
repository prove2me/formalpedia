-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a401377
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:47.695151+00:00
-- url     : https://prove2.me/submissions/cbcfbd28-f23e-46c9-86e2-6e165bb4692a

import Mathlib
import Definitions.hex_5e.hex_2e.Def_Sublemma_Rem_oeis_a401377

set_option autoImplicit false

open Problem
open Function
open scoped Classical

namespace Problem

lemma sigma_sq {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors.sum id = p ^ 2 + p + 1 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

lemma sigma_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ((p * q) ^ 2).divisors.sum id = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
  rw [mul_pow, ← sigma_sq hp, ← sigma_sq hq]
  simpa only [ArithmeticFunction.sigma_one_apply, id] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      (((Nat.coprime_primes hp hq).mpr hne).pow 2 2)

lemma residue {l x : ℕ} (hl : l.Prime) (hd : l ∣ x ^ 2 + x + 1) : l % 3 ≠ 2 := by
  intro h
  have := Fact.mk hl
  have hz := (ZMod.natCast_eq_zero_iff _ l).mpr hd
  push_cast at hz
  have hc : (x : ZMod l) ^ 3 = 1 := by linear_combination ((x : ZMod l) - 1) * hz
  have hx : (x : ZMod l) ≠ 0 := by rintro he; simp [he] at hz
  have hg : Nat.gcd 3 (l - 1) = 1 := by rw [Nat.gcd_rec, show (l - 1) % 3 = 1 by omega]; rfl
  have he := pow_gcd_eq_one.mpr ⟨hc, ZMod.pow_card_sub_one_eq_one hx⟩
  rw [hg, pow_one] at he
  rw [he] at hz
  have h3 : ((3 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination hz
  have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp h3)
  omega

lemma not_nine (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff _ 9).mpr h
  push_cast at this
  generalize (x : ZMod 9) = y at this
  revert y
  decide

lemma mod_three {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) (h : ¬ 3 ∣ x ^ 2 + x + 1) : x % 3 = 2 := by
  have h0 : ¬ 3 ∣ x := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp d; omega
  have h1 : x % 3 ≠ 1 := by
    intro he
    apply h
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    have hx1 : (x : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, he]; rfl
    push_cast
    rw [hx1]
    decide
  omega

lemma primePower {n b : ℕ} (hn : n ≠ 0) (h : ∀ d, d.Prime → d ∣ n → d = b) :
    ∃ k, n = b ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun hd hdn => h _ hd hdn)⟩

lemma dvd_one {n b : ℕ} (hn : n ≠ 0) (h : ∀ d, d.Prime → d ∣ n → d = b)
    (h2 : ¬ b ^ 2 ∣ n) : n ∣ b := by
  obtain ⟨k, rfl⟩ := primePower hn h
  have hk : k < 2 := by by_contra! he; exact h2 (pow_dvd_pow b he)
  interval_cases k <;> simp

lemma dvd_pair {n a b : ℕ} (hn : n ≠ 0) (h : ∀ d, d.Prime → d ∣ n → d = a ∨ d = b)
    (ha : ¬ a ^ 2 ∣ n) (hb : ¬ b ^ 2 ∣ n) : n ∣ a * b := by
  by_cases hd : a ∣ n
  · obtain ⟨m, rfl⟩ := hd
    apply mul_dvd_mul_left
    apply dvd_one (by rintro rfl; simp at hn) _ (fun t => hb (dvd_mul_of_dvd_right t a))
    intro d hp hm
    apply (h d hp (dvd_mul_of_dvd_right hm a)).resolve_left
    rintro rfl
    exact ha (by rw [pow_two]; exact mul_dvd_mul_left _ hm)
  · apply dvd_mul_of_dvd_right _ a
    exact dvd_one hn (fun d hp hm => (h d hp hm).resolve_left (fun e => hd (e ▸ hm))) hb

lemma not_self {p : ℕ} (hp : p.Prime) : ¬ p ∣ p ^ 2 + p + 1 := by
  simp [Nat.dvd_add_right, pow_two, hp.not_dvd_one]

end Problem

open Problem in
theorem solution : ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    2 ≤ coprimePrimeCount ((p * q) ^ 2) := by
  intro p q hp hq hpq hgap
  obtain ⟨t, ht, hpt, ht2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hq2 : q ≤ 2 * p := by by_contra! h; exact hgap t hpt (by omega) ht
  unfold coprimePrimeCount
  rw [sigma_pq hp hq hpq.ne]
  by_cases small : p < 5
  · have : q ≤ 8 := by omega
    interval_cases p <;> interval_cases q <;>
      first | omega | (norm_num at hp; done) | (norm_num at hq; done) | skip
    · refine Finset.one_lt_card.mpr ⟨7, ?_, 13, ?_, by decide⟩ <;>
        simp only [Finset.mem_filter, Nat.mem_primeFactors] <;> decide
    · refine Finset.one_lt_card.mpr ⟨13, ?_, 31, ?_, by decide⟩ <;>
        simp only [Finset.mem_filter, Nat.mem_primeFactors] <;> decide
  set A := p ^ 2 + p + 1
  set B := q ^ 2 + q + 1
  have good (d : ℕ) (hd : d.Prime) (hm : d ∣ A * B) (dp : d ≠ p) (dq : d ≠ q) :
      d ∈ ((A * B).primeFactors.filter fun r => ¬ r ∣ (p * q) ^ 2) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hd, hm, by positivity⟩, ?_⟩
    intro h
    rcases hd.dvd_mul.mp (hd.dvd_of_dvd_pow h) with h | h
    · exact dp ((Nat.prime_dvd_prime_iff_eq hd hp).mp h)
    · exact dq ((Nat.prime_dvd_prime_iff_eq hd hq).mp h)
  by_contra hc
  change ¬ 1 < _ at hc
  rw [Finset.one_lt_card] at hc
  push Not at hc
  have hpA : ¬ p ∣ A := not_self hp
  have hqB : ¬ q ∣ B := not_self hq
  have ha : A ≠ 0 := by positivity
  have hb : B ≠ 0 := by positivity
  have bound : ¬ q ^ 2 ∣ A := by
    intro h
    have := Nat.le_of_dvd (by positivity) h
    dsimp [A] at this
    nlinarith
  obtain ⟨r, hr, hrA, rp, rq⟩ : ∃ r, r.Prime ∧ r ∣ A ∧ r ≠ p ∧ r ≠ q := by
    by_contra! h
    have := dvd_one ha (fun d hd hdA => h d hd hdA (fun e => hpA (e ▸ hdA))) bound
    have := Nat.le_of_dvd hq.pos this
    dsimp [A] at this
    nlinarith
  have unique d hd hm dp dq := hc _ (good d hd hm dp dq) _ (good r hr (dvd_mul_of_dvd_left hrA B) rp rq)
  have left d hd (hm : d ∣ A) : d = q ∨ d = r :=
    or_iff_not_imp_left.mpr (unique d hd (dvd_mul_of_dvd_left hm B) (fun e => hpA (e ▸ hm)))
  have right d hd (hm : d ∣ B) : d = p ∨ d = r :=
    or_iff_not_imp_left.mpr (fun dp => unique d hd (dvd_mul_of_dvd_right hm A) dp (fun e => hqB (e ▸ hm)))
  by_cases e : r = 3
  · subst r
    have := Nat.le_of_dvd (Nat.mul_pos hq.pos (by decide : 0 < 3))
      (dvd_pair ha left bound (not_nine p))
    dsimp [A] at this
    nlinarith
  have h3 : ¬ 3 ∣ A * B := fun h => e (unique 3 Nat.prime_three h (by omega) (by omega)).symm
  have mp := mod_three hp (by omega) (fun h => h3 (dvd_mul_of_dvd_left h B))
  have mq := mod_three hq (by omega) (fun h => h3 (dvd_mul_of_dvd_right h A))
  obtain ⟨a, ha'⟩ := primePower ha (fun d hd hm =>
    (left d hd hm).resolve_left (fun e => residue hq (e ▸ hm : q ∣ A) mq))
  obtain ⟨b, hb'⟩ := primePower hb (fun d hd hm =>
    (right d hd hm).resolve_left (fun e => residue hp (e ▸ hm : p ∣ B) mp))
  have hr7 : 7 ≤ r := by
    have hm := residue hr hrA
    by_contra! h
    interval_cases r <;> contradiction
  have hAB : A < B := by dsimp [A, B]; nlinarith
  rw [ha', hb', Nat.pow_lt_pow_iff_right hr.one_lt] at hAB
  have hd : A * r ∣ B := by rw [ha', hb', ← pow_succ]; exact pow_dvd_pow r hAB
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
  dsimp [A, B] at this
  nlinarith
