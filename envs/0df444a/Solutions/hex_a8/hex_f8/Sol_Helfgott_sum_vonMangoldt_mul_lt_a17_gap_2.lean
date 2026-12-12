-- Prove2me | solution 2 for Helfgott.sum_vonMangoldt_mul_lt_a17_gap
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T17:28:09.07752+00:00
-- url     : https://prove2.me/submissions/a29b9ce3-cc24-490a-889e-e7142929dc6a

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

-- This single affine minorant avoids a separate partial sum at each cutoff.
private lemma lower (k : ℕ) : 0.99975 * (k : ℝ) - 640 ≤ Chebyshev.psi k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases lt_or_ge (k : ℝ) 1500 with h | h
  · have hlog : Real.log ((k : ℝ) + 1) ≤ 11 := by
      calc
        _ ≤ Real.log ((2 : ℝ) ^ 11) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ 11 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have hm := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk
    linarith [Chebyshev.psi_ge k]
  rcases le_or_gt (k : ℝ) (10 ^ 10) with hu | hu
  · have he := (abs_le.mp (Helfgott.psi_cert_gap k h hu)).1
    linarith [sq_nonneg (Real.sqrt (k : ℝ) - 1600), Real.sq_sqrt hk]
  · linarith [(abs_le.mp (tail_error hu)).1]

private lemma weighted (N : ℕ) :
    ∑ k ∈ Icc 1 N, ArithmeticFunction.vonMangoldt k * (k : ℝ) ≤
      N * Chebyshev.psi N - 0.99975 * N * ((N : ℝ) - 1) / 2 + 640 * N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : Chebyshev.psi (↑(n + 1) : ℝ) =
        Chebyshev.psi n + ArithmeticFunction.vonMangoldt (n + 1) := by
      simp only [Chebyshev.psi, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le n)]
    rw [sum_Icc_succ_top (by omega), hstep]
    push_cast
    linarith only [ih, lower n]

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by
  let N := ⌊y⌋₊
  have hn : 25000000 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN : (25000000 : ℝ) ≤ N := by exact_mod_cast hn
  have hpos : (0 : ℝ) < N := by linarith
  have htop := mul_le_mul_of_nonneg_left (endpoint hN) hpos.le
  have hslack : 0 < (N : ℝ) * (0.0000319 * N - 640.499875) :=
    mul_pos hpos (by linarith)
  have hsq : (N : ℝ) ^ 2 ≤ y ^ 2 :=
    pow_le_pow_left₀ hpos.le (Nat.floor_le (by linarith)) _
  exact lt_of_le_of_lt (weighted N) (by linarith only [htop, hslack, hsq])
