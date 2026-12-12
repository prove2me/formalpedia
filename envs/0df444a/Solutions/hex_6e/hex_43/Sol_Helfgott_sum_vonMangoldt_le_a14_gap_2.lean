-- Prove2me | solution 2 for Helfgott.sum_vonMangoldt_le_a14_gap
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T17:28:05.148553+00:00
-- url     : https://prove2.me/submissions/92714c08-b3c0-445c-a0ce-e8652d928a25

-- Lean formalization by OpenAI Codex for Barry Zhou.
-- The finite certificate is shared with Barry_Wu's reduction. For the tail,
-- Dusart's proved row suffices in place of the stronger Rosser–Schoenfeld row.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_84.hex_ef.Thm_TaoFivePrimes_dusart_table1_psi_bound_row_23_20261114

open Finset

private lemma tail_error {x : ℝ} (hx : 10 ^ 10 < x) :
    |Chebyshev.psi x - x| ≤ 0.0002431 * x := by
  have h23 : Real.exp 23 ≤ x := by
    calc
      Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 23 := pow_le_pow_left₀ (Real.exp_pos 1).le
        (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ 10 ^ 10 := by norm_num
      _ ≤ x := hx.le
  have h := TaoFivePrimes.dusart_table1_psi_bound_row_23_20261114 x h23
  linarith

private lemma endpoint {x : ℝ} (hx : 25000000 ≤ x) :
    Chebyshev.psi x ≤ 1.0002431 * x := by
  rcases le_or_gt x (10 ^ 10) with h | h
  · have he := (abs_le.mp (Helfgott.psi_cert_gap x (by linarith) h)).2
    linarith [sq_nonneg (Real.sqrt x - 2000), Real.sq_sqrt (show 0 ≤ x by linarith)]
  · linarith [(abs_le.mp (tail_error h)).2]

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by
  rw [show Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ by ext n; simp only [mem_Icc, mem_Ioc]; omega]
  change Chebyshev.psi y ≤ 1.0004 * y
  linarith [endpoint (x := y) (by linarith)]
