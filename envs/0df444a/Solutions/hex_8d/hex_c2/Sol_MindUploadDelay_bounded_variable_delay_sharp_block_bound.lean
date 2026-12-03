-- Prove2me | solution 1 for MindUploadDelay.bounded_variable_delay_sharp_block_bound
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:45:53.483187+00:00
-- url     : https://prove2.me/submissions/26716073-e5f4-4d02-b985-72ba9177ba78

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem solution
    (d : Nat) (q R C : ℝ) (hq : 0 ≤ q) (hqc : q < 1) (hC : 0 ≤ C) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = q →
      ∀ (δ : Nat → Nat) (e : Nat → ℝ),
      (∀ t, δ t ≤ d) →
      (∀ i, i ≤ d → e i ≤ R + C) →
      (∀ t, e (t + d + 1) ≤ a * e (t + d) +
        b * e (t + d - δ t) + (1 - q) * R) →
      ∀ n, e n ≤ R + C * q ^ (n / (d + 1))) ∧
    (∃ e : Nat → ℝ,
      (∀ i, i ≤ d → e i = R + C) ∧
      (∀ t, e (t + d + 1) = q * e t + (1 - q) * R) ∧
      ∀ n, e n = R + C * q ^ (n / (d + 1))) := by
  let B := fun n : ℕ => R + C * q ^ (n / (d + 1))
  have init (i : ℕ) (hi : i ≤ d) : B i = R + C := by
    simp [B, Nat.div_eq_of_lt (show i < d + 1 by omega)]
  have shift (t : ℕ) : B (t + d + 1) = q * B t + (1 - q) * R := by
    dsimp [B]
    rw [Nat.add_assoc, Nat.add_div_right t (Nat.zero_lt_succ d), pow_succ]
    ring
  constructor
  · intro a b ha hb hab δ e hδ hinit hstep n
    change e n ≤ B n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ d
      · rw [init n hn]
        exact hinit n hn
      · let t := n - (d + 1)
        have ht : t + d + 1 = n := by dsimp [t]; omega
        have window (j : ℕ) (hj : t ≤ j) (hjn : j < n) : e j ≤ B t := by
          apply (ih j hjn).trans
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq hqc.le (Nat.div_le_div_right hj)) hC) _
        have h1 := window (t + d) (by omega) (by omega)
        have h2 := window (t + d - δ t) (by have := hδ t; omega) (by omega)
        rw [← ht, shift]
        calc
          e (t + d + 1) ≤ _ := hstep t
          _ ≤ a * B t + b * B t + (1 - q) * R :=
            add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
              (mul_le_mul_of_nonneg_left h2 hb)) _
          _ = q * B t + (1 - q) * R := by rw [← hab]; ring
  · exact ⟨B, init, shift, fun _ => rfl⟩
