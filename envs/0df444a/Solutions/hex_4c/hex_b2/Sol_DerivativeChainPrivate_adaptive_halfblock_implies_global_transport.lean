-- Prove2me | solution 1 for DerivativeChainPrivate.adaptive_halfblock_implies_global_transport
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T04:10:40.509133+00:00
-- url     : https://prove2.me/submissions/2c682511-76b1-40a8-a3da-2e86460f2797

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution (C : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (W σ : ℕ → ℝ) (hσ1 : σ 1 = 0)
    (hblock : ∀ k, 2 ≤ k → k ≤ n →
      ∑ m ∈ Finset.Icc ((k + 1) / 2 + 1) k, W m ≤ C * (σ k - σ ((k + 1) / 2))) :
    ∑ m ∈ Finset.Icc 2 n, W m ≤ C * σ n := by
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ m ∈ Finset.Icc 2 k, W m ≤ C * σ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hkn
      by_cases hk2 : k = 1
      · subst hk2
        simp [hσ1]
      · have hk_ge2 : 2 ≤ k := by omega
        set h : ℕ := (k + 1) / 2 with hh_def
        have hh1 : 1 ≤ h := by omega
        have hhk : h < k := by omega
        have hhn : h ≤ n := by omega
        have hih := ih h hhk hh1 hhn
        have hb := hblock k hk_ge2 hkn
        have hsplit : Finset.Icc 2 k = Finset.Icc 2 h ∪ Finset.Icc (h + 1) k := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Icc 2 h) (Finset.Icc (h + 1) k) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        linarith
  exact hall n hn le_rfl

