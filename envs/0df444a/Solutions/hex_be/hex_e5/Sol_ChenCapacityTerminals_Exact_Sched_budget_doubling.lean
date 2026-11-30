-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.budget_doubling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:10.381031+00:00
-- url     : https://prove2.me/submissions/5af3c72f-a038-4082-9222-cb750b561d5b

import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} (Xs : Finset (Finset V)) (f : Finset V → ℝ) (b : V → ℝ)
    (hb : ∀ X ∈ Xs, 0 ≤ X.sum b) (L lam R : ℝ) (hL : 0 < L) (hLl : L ≤ lam)
    (hR : 0 < R) (hrat : ∀ X ∈ Xs, lam * X.sum b / R ≤ f X) :
    -- the conditioning test at rate U/p, U = 2L, succeeds once p ≥ 2R
    (∀ p : ℝ, 2 * R ≤ p → ∀ X ∈ Xs, (2 * L) / p * X.sum b ≤ f X) ∧
    -- the geometric budgets 1, 2, ..., 2^k cost at most (k+1) M + 8 n R when 2^(k-1) < 2R
    (∀ (M n : ℝ) (k : ℕ), 0 ≤ n → (k = 0 ∨ (2 : ℝ) ^ (k - 1) < 2 * R) → 1 ≤ R →
      (∑ i ∈ range (k + 1), (M + n * 2 ^ i)) ≤ (k + 1) * M + 8 * n * R) := by
  refine ⟨fun p hp X hX => ?_, fun M n k hn hk hR1 => ?_⟩
  · have hp0 : 0 < p := by linarith
    have h := hrat X hX
    have hbX := hb X hX
    calc (2 * L) / p * X.sum b ≤ lam / R * X.sum b := by
          apply mul_le_mul_of_nonneg_right _ hbX
          rw [div_le_div_iff₀ hp0 hR]
          nlinarith
      _ = lam * X.sum b / R := by ring
      _ ≤ f X := h
  · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hgeom : (∑ i ∈ range (k + 1), (2 : ℝ) ^ i) = 2 ^ (k + 1) - 1 := by
      have := geom_sum_mul (2 : ℝ) (k + 1)
      linarith
    rw [hgeom]
    have hpow : (2 : ℝ) ^ (k + 1) ≤ 8 * R := by
      rcases hk with hk | hk
      · subst hk; norm_num; linarith
      · rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; norm_num; linarith
        · have : (2 : ℝ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by
            rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
          rw [this]; linarith
    push_cast
    nlinarith
