-- Prove2me | solution 1 for LefebvreLemmas.ineq_le_central_binom_div_four_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:20.268678+00:00
-- url     : https://prove2.me/submissions/5c088651-0ea6-4254-8114-1fa1f6e174cd

import Mathlib

set_option autoImplicit false

private lemma step (m : ℕ) : ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) =
    (m.centralBinom : ℝ) / 4 ^ m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
  have hrec : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc : ((m + 1).centralBinom : ℝ) = 2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) / ((m : ℝ) + 1) := by
    rw [eq_div_iff hm.ne']
    linarith
  rw [hc, pow_succ]
  field_simp
  ring

private lemma sq_bound (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 * (4 * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ m hm ih =>
    rw [step m]
    set P := (m.centralBinom : ℝ) / 4 ^ m with hP
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hr : 4 * (m : ℝ) ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (4 * ((m : ℝ) + 1)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc (1 : ℝ) ≤ P ^ 2 * (4 * (m : ℝ)) := ih
      _ ≤ P ^ 2 * (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (4 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = (P * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))) ^ 2 * (4 * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; ring

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ (n.centralBinom : ℝ) / 4 ^ n := by
  have h := sq_bound n hn
  have hP0 : 0 ≤ (n.centralBinom : ℝ) / 4 ^ n := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← pow_le_pow_iff_left₀ (by positivity) hP0 two_ne_zero, div_pow, one_pow, mul_pow,
    Real.sq_sqrt hn0.le, div_le_iff₀ (by positivity)]
  linarith
