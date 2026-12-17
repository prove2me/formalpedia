-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a255242
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:32:11.344669+00:00
-- url     : https://prove2.me/submissions/16088826-78f0-4e1f-9f9b-f841f3e6bbb5

import Mathlib

set_option autoImplicit false

namespace Problem
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

/-! The recursions say `L f * (2 - ζ) = r` in the Dirichlet ring; all three identities
follow by ring arithmetic there, using `L H * (2 - ζ) = 1`. -/

def L (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, rfl⟩

@[simp] lemma ad (f g : ArithmeticFunction ℤ) (n : ℕ) : (f + g) n = f n + g n := rfl

@[simp] lemma ng (f : ArithmeticFunction ℤ) (n : ℕ) : (-f) n = -f n := rfl

@[simp] lemma LA (f : ℕ → ℤ) (n : ℕ) : L f n = if n = 0 then 0 else f n := rfl

lemma K (f : ℕ → ℤ) (r : ArithmeticFunction ℤ)
    (h : ∀ n, 0 < n → f n = r n + ∑ d ∈ n.properDivisors, f d) : L f * (2 - ζ) = r := by
  ext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [show L f * (2 - ζ) = L f + L f + -(L f * ζ) by ring]
  simp only [ad, ng]
  rw [coe_mul_zeta_apply, ← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons,
    Finset.sum_congr rfl fun d hd => (LA f d).trans (if_neg (Nat.pos_of_mem_properDivisors hd).ne')]
  simp [hn.ne']; linarith [h n hn]

lemma M (p f : ℕ → ℤ) (n : ℕ) :
    (L p * L f) n = ∑ d ∈ n.divisors, p d * f (n / d) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal fun i j => L p i * L f j]
  exact Finset.sum_congr rfl fun d hd => by
    simp [L, (Nat.pos_of_mem_divisors hd).ne', (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne']

theorem sol : (∀ a g H B : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n → a n = ∑ d ∈ n.properDivisors, (a d + d)) →
      (∀ n : ℕ, 1 ≤ n →
        g n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, g d) →
      (H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d) →
      (B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) →
      ∀ n : ℕ, 1 ≤ n →
        2 * a n = g n - n ∧
        a n = ∑ d ∈ n.divisors,
          ((ArithmeticFunction.sigma 1 d : ℤ) - d) * H (n / d) ∧
        a n = ∑ d ∈ n.divisors, ((d : ℤ) - (Nat.totient d : ℤ)) * B (n / d)) := by
  intro a g H B ha hg hH hB n hn
  have hn0 : n ≠ 0 := by omega
  have hσ (n : ℕ) : (σ 1 n : ℤ) = n + ∑ d ∈ n.properDivisors, (d : ℤ) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; push_cast; ring
  have e := K a (L (σ 1 ·) + -L (·)) fun n hn => by
    simp [hn.ne', ha n hn, hσ, Finset.sum_add_distrib]; ring
  have eg := K g (L (σ 1 ·)) fun n hn => by simp [hn.ne', hg n hn]
  have ei := K (·) (L (·) + L (·) + -L (σ 1 ·)) fun n hn => by simp [hn.ne', hσ]; ring
  have eφ := K (Nat.totient ·) (L (Nat.totient ·) + L (Nat.totient ·) + -L (·)) fun n hn => by
    have := congrArg (Nat.cast (R := ℤ)) (Nat.sum_totient n)
    rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at this
    push_cast at this; simp [hn.ne']; linarith
  have eh := K H 1 fun n hn => by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp [hH.1]
    · rw [hH.2 n h2, ArithmeticFunction.one_apply, if_neg (by omega), zero_add]
  have eb := K B ζ fun n hn => by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp [hB.1]
    · simp [hB.2 n h2, hn.ne']
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (· n) (show L g = L a + L a + L (·) by
      linear_combination (L a + L a + L (·) - L g) * eh + L H * (eg - e - e - ei))
    simp [hn0] at this; linarith
  · have := congrArg (· n) (show L a + L (·) * L H = L (σ 1 ·) * L H by
      linear_combination L H * e - L a * eh)
    simp [hn0, M _ _ n, sub_mul] at this ⊢; linarith
  · have := congrArg (· n) (show L a + L (Nat.totient ·) * L B = L (·) * L B by
      linear_combination ((L (·) - L (Nat.totient ·)) * L B - L a) * eh + L H * (e - (L (·) - L (Nat.totient ·)) * eb + ei - eφ))
    simp [hn0, M _ _ n, sub_mul] at this ⊢; linarith

end Problem

theorem solution :
    ∀ a g H B : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n → a n = ∑ d ∈ n.properDivisors, (a d + d)) →
      (∀ n : ℕ, 1 ≤ n →
        g n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, g d) →
      (H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d) →
      (B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) →
      ∀ n : ℕ, 1 ≤ n →
        2 * a n = g n - n ∧
        a n = ∑ d ∈ n.divisors,
          ((ArithmeticFunction.sigma 1 d : ℤ) - d) * H (n / d) ∧
        a n = ∑ d ∈ n.divisors, ((d : ℤ) - (Nat.totient d : ℤ)) * B (n / d) := Problem.sol
