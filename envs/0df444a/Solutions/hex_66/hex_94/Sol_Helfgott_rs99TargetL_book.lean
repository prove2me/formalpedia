-- Prove2me | solution 1 for Helfgott.rs99TargetL_book
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:42:51.394213+00:00
-- url     : https://prove2.me/submissions/65903616-2a14-4e84-b23d-d7317e8b5f54

import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

open Finset
open scoped ArithmeticFunction.Moebius

theorem solution :
    ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x) →
    (∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x) →
    (∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
      10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)) →
    (∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
      |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
    ∀ x : ℝ, 11815 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  intro _ _ _ _ _
  exact Helfgott.ramare_moebius_book
