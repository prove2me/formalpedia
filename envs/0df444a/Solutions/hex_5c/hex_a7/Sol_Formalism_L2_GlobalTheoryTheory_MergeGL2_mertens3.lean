-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.mertens3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T11:39:12.158927+00:00
-- url     : https://prove2.me/submissions/2a718807-24c7-4b1e-ac35-55fbd73804a4

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset
open scoped ArithmeticFunction.vonMangoldt

private noncomputable def psiSum (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, Λ k

private lemma psiSum_bound (n : ℕ) : psiSum n ≤ (Real.log 4 + 4) * n := by
  have intervals : Icc 1 n = Ioc 0 n := by ext k; simp [Nat.lt_iff_add_one_le]
  simpa [psiSum, intervals, Chebyshev.psi] using
    (Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (Nat.cast_nonneg n))

private lemma weighted_sum_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, Λ k / (k : ℝ) ≤
      (Real.log 4 + 4) * ((harmonic n : ℝ) - 1) + psiSum n / n := by
  let C : ℝ := Real.log 4 + 4
  change _ ≤ C * _ + _
  induction n, hn using Nat.le_induction with
  | base => norm_num [psiSum, harmonic_succ, harmonic_zero]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : 0 < (n : ℝ) + 1 := by linarith
    have hcor : psiSum n / n ≤ C / (n + 1) + psiSum n / (n + 1) := by
      have bound : psiSum n ≤ C * n := psiSum_bound n
      field_simp [hn'.ne', hn1.ne']
      nlinarith
    have hpsi : psiSum (n + 1) = psiSum n + Λ (n + 1) := by
      simp [psiSum, sum_Icc_succ_top]
    rw [sum_Icc_succ_top (by omega), harmonic_succ, hpsi]
    push_cast
    calc
      _ ≤ (C * ((harmonic n : ℝ) - 1) + psiSum n / n) + Λ (n + 1) / (n + 1 : ℝ) := by linarith
      _ ≤ (C * ((harmonic n : ℝ) - 1) + (C / (n + 1) + psiSum n / (n + 1))) + Λ (n + 1) / (n + 1 : ℝ) := by linarith
      _ = _ := by ring

theorem solution (y : ℝ) (hy : 2 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) / (n : ℝ) ≤ 3 * (Real.log 4 + 4) * Real.log y := by
  let N := ⌊y⌋₊
  have hy1 : 1 ≤ y := by linarith
  have hN : 1 ≤ N := Nat.floor_pos.mpr hy1
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hC : 0 ≤ Real.log 4 + 4 := by positivity
  have hquot : psiSum N / N ≤ Real.log 4 + 4 := (div_le_iff₀ hN').mpr (psiSum_bound N)
  have hlog : 1 / 2 ≤ Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    have hmon := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
    norm_num at h
    linarith
  calc
    _ ≤ (Real.log 4 + 4) * ((harmonic N : ℝ) - 1) + psiSum N / N := weighted_sum_bound N hN
    _ ≤ (Real.log 4 + 4) * (harmonic N : ℝ) := by linarith
    _ ≤ (Real.log 4 + 4) * (1 + Real.log y) := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log y hy1) hC
    _ ≤ 3 * (Real.log 4 + 4) * Real.log y := by nlinarith [mul_nonneg hC (show 0 ≤ 2 * Real.log y - 1 by linarith)]
