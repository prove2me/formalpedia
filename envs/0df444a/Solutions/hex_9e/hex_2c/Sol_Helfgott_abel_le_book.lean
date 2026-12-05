-- Prove2me | solution 1 for Helfgott.abel_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T10:04:25.036161+00:00
-- url     : https://prove2.me/submissions/9c40242f-e957-4bd6-947f-54e00fb35121

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

/-
Direct port of `abel_le` from calr3/ternary-goldbach MinorArcs/Prop1312.lean.
The proof is a discrete induction keeping the defect g(k)(F(k)-S(k)); no integrals.
-/

theorem solution {f g F : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ n, a ≤ n → n < b → g (n + 1) ≤ g n) (hg0 : 0 ≤ g b)
    (hS : ∀ n, a ≤ n → n ≤ b → ∑ m ∈ Finset.Icc a n, f m ≤ F n) :
    ∑ n ∈ Finset.Icc a b, f n * g n ≤
      g a * F a + ∑ n ∈ Finset.Ioc a b, g n * (F n - F (n - 1)) := by
  have key : ∀ k, a ≤ k → k ≤ b →
      ∑ n ∈ Finset.Icc a k, f n * g n ≤
        g a * F a + ∑ n ∈ Finset.Ioc a k, g n * (F n - F (n - 1)) -
          g k * (F k - ∑ m ∈ Finset.Icc a k, f m) := by
    intro k hak hkb
    induction k, hak using Nat.le_induction with
    | base => simp; linarith [mul_comm (f a) (g a)]
    | succ k hak ih =>
      have ih' := ih (by omega)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Ioc_succ_top hak,
        Nat.add_sub_cancel]
      have hgk := hg k hak (by omega)
      have hSk := hS k hak (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hgk (sub_nonneg.2 hSk)]
  have hkey := key b hab le_rfl
  have hdef : 0 ≤ g b * (F b - ∑ m ∈ Finset.Icc a b, f m) :=
    mul_nonneg hg0 (sub_nonneg.2 (hS b hab le_rfl))
  linarith
