-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_2_charge_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:22:40.461982+00:00
-- url     : https://prove2.me/submissions/a84864a3-8254-4241-b475-ef334a8d07c2

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith

theorem solution :
    (∀ (d c : ℤ), 1 ≤ d → d ∣ c → -d ≤ c → c ≤ d → c = -d ∨ c = 0 ∨ c = d) ∧
    (∀ (r w : ℤ), 2 * (w - 1) - r = 2 * w - (r + 2)) ∧
    (∀ (a b d : ℤ), 1 ≤ d → ¬ (a - b = d ∧ a - b = -d)) ∧
    (∀ (a b : ℕ), 0 < a → 0 < b →
      ((b / Nat.gcd a b : ℕ) : ℤ) * a + ((a / Nat.gcd a b : ℕ) : ℤ) * (-(b : ℤ)) = 0 ∧
      0 < b / Nat.gcd a b ∧ 0 < a / Nat.gcd a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d c hd ⟨k, hk⟩ h1 h2
    subst hk
    have hk1 : -1 ≤ k := by
      by_contra h; push Not at h
      have : d * k ≤ d * (-2) := by apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    have hk2 : k ≤ 1 := by
      by_contra h; push Not at h
      have : d * 2 ≤ d * k := by apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    interval_cases k <;> simp
  · intro r w; ring
  · intro a b d hd ⟨h1, h2⟩; linarith
  · intro a b ha hb
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    refine ⟨?_, Nat.div_pos (Nat.le_of_dvd hb hgb) hg, Nat.div_pos (Nat.le_of_dvd ha hga) hg⟩
    generalize Nat.gcd a b = g at hg hga hgb ⊢
    obtain ⟨a', rfl⟩ := hga
    obtain ⟨b', rfl⟩ := hgb
    rw [Nat.mul_div_cancel_left b' hg, Nat.mul_div_cancel_left a' hg]
    push_cast; ring
