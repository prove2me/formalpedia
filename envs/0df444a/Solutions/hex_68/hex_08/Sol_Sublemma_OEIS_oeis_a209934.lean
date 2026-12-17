-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a209934
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:07.936853+00:00
-- url     : https://prove2.me/submissions/e13191b1-ff6c-4e65-9f0e-fd1e42a3dc8b

import Mathlib
import Definitions.hex_ef.hex_85.Def_Sublemma_Rem_oeis_a209934

set_option autoImplicit false

open Problem

namespace OMA.A209934Proof
open Problem Finset
abbrev L (k m : ℕ) : Prop := m.primeFactorsList.length = k
theorem lm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq
theorem nz {k m : ℕ} (hk : 0 < k) (hm : L k m) : m ≠ 0 := by rintro rfl; simp [L] at hm; omega
theorem d {k m : ℕ} (hm : m ≠ 0) : L (k + 1) (2 * m) ↔ L k m := by
  simp only [L, lm two_ne_zero hm, Nat.primeFactorsList_prime Nat.prime_two,
    List.length_singleton]; omega
theorem inf {k : ℕ} (hk : 0 < k) : (Set.ofPred (L k)).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (f := (2 ^ (k - 1) * ·)) (fun a _ b _ h ↦
    mul_left_cancel₀ (by positivity) h) (fun q hq ↦ ?_) Nat.infinite_setOfPred_prime
  change q.Prime at hq
  change L k (2 ^ (k - 1) * q)
  simp only [L, lm (pow_ne_zero _ two_ne_zero) hq.ne_zero, Nat.prime_two.primeFactorsList_pow,
    List.length_replicate, Nat.primeFactorsList_prime hq, List.length_singleton]; omega
theorem cle {k x : ℕ} (hk : 0 < k) : Nat.count (L k) x ≤ Nat.count (L (k + 1)) (2 * x) := by
  simp only [Nat.count_eq_card_filter_range]
  refine card_le_card_of_injOn (2 * ·) (fun m hm ↦ ?_) (fun a _ b _ h ↦ by change 2 * a = 2 * b at h; omega)
  simp only [mem_coe, mem_filter, mem_range] at hm ⊢
  exact ⟨by omega, (d (nz hk hm.2)).2 hm.2⟩
theorem gr (k : ℕ) : (k + 2) * 2 ^ k ≤ 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, pow_succ 3]; nlinarith [Nat.one_le_two_pow (n := k)]
theorem ce {C k x : ℕ} (hk : 0 < k) (hC : 2 * C ≤ k) (hx : x ≤ C * 2 ^ k) :
    Nat.count (L (k + 1)) (2 * x) = Nat.count (L k) x := by
  have ev : ∀ m < 2 * x, L (k + 1) m → 2 ∣ m := fun m hm hl ↦ by
    have h0 := nz (by omega) hl
    by_contra hd
    have hp := List.pow_card_le_prod m.primeFactorsList 3 fun q hq ↦ by
      have := (Nat.prime_of_mem_primeFactorsList hq).two_le
      have : q ≠ 2 := fun e ↦ hd (e ▸ Nat.dvd_of_mem_primeFactorsList hq)
      omega
    rw [Nat.prod_primeFactorsList h0, hl, pow_succ] at hp
    have := gr k
    have := Nat.mul_lt_mul_of_pos_right (show 2 * C < k + 2 by omega)
      (show 0 < 2 ^ k by positivity)
    nlinarith
  apply le_antisymm _ (cle hk)
  simp only [Nat.count_eq_card_filter_range]
  refine card_le_card_of_injOn (· / 2) (fun m hm ↦ ?_) (fun a ha b hb h ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_range] at hm ⊢
    obtain ⟨a, rfl⟩ := ev m hm.1 hm.2
    have ha : a ≠ 0 := by rintro rfl; exact nz (k := k + 1) (by omega) hm.2 rfl
    simp only [Nat.mul_div_cancel_left _ two_pos]
    exact ⟨by omega, (d ha).1 hm.2⟩
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    obtain ⟨u, rfl⟩ := ev a ha.1 ha.2
    obtain ⟨v, rfl⟩ := ev b hb.1 hb.2
    simp at h; omega
theorem pl (n : ℕ) {k : ℕ} (hk : 0 < k) : L k (p k n) := Nat.nth_mem_of_infinite (inf hk) _
theorem pc (n : ℕ) {k : ℕ} (hk : 0 < k) : Nat.count (L k) (p k n) = n - 1 :=
  Nat.count_nth_of_infinite (inf hk) _
theorem pb (n : ℕ) {k : ℕ} (hk : 0 < k) : p k n ≤ p 1 n * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · change p 1 n ≤ p 1 n * 2; omega
    have hd := (d (nz h (pl n h))).2 (pl n h)
    have hc := cle (x := p k n) h
    rw [pc n h] at hc
    have := Nat.nth_monotone (inf (by omega : 0 < k + 1)) hc
    rw [Nat.nth_count hd] at this
    change p (k + 1) n ≤ _ at this
    rw [pow_succ]; nlinarith [ih h]
theorem bs (n : ℕ) {k : ℕ} (hk : 0 < k) (h : 2 * (p 1 n ^ 2) ≤ k) : b n (k + 1) = b n k := by
  have hb : p k n ^ 2 ≤ p 1 n ^ 2 * 2 ^ (2 * k) := by
    rw [pow_mul', ← mul_pow]; exact Nat.pow_le_pow_left (pb n hk) _
  have hr := Nat.nth_count ((d (nz hk (pl n hk))).2 (pl n hk))
  rw [ce hk (by nlinarith [Nat.le_mul_self (p 1 n)]) (pb n hk), pc n hk] at hr
  unfold b
  rw [show p (k + 1) n = 2 * p k n from hr, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
    show (2 * p k n) ^ 2 = 2 * (2 * p k n ^ 2) by ring, ce (C := p 1 n ^ 2) (by omega) (by omega)
    (by rw [pow_succ 2 (2 * k), ← mul_assoc]; omega), ce (C := p 1 n ^ 2) (by omega) (by omega) hb]
end OMA.A209934Proof
open Problem OMA.A209934Proof in
theorem solution : ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k → b n k = b n K := by
  intro n _
  refine ⟨2 * p 1 n ^ 2 + 1, by omega, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [bs n (by omega) (by omega), ih]
