-- Prove2me | solution 1 for AutobidInapprox.thm45_revenue_bound_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:22:47.703123+00:00
-- url     : https://prove2.me/submissions/460d7b4e-c4f9-488e-836c-7455903832f6

import Mathlib
import Theorems.hex_75.hex_7b.Thm_AutobidInapprox_rev_param_bound

open AutobidInapprox

theorem solution (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K))) (hβ : β = η * M)
    (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T) (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card)
    (hit : ℕ → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, hit t ≤ OPT)
    (avgRev : ℝ)
    (h16 : avgRev ≤ η * (d * (s * M + K)) + d * s * β + (1 - (Ts.card : ℝ) / T) * nC +
      (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t + 2 * nC / M) :
    avgRev ≤ 4 * δ * nC + OPT := by
  have hpar := rev_param_bound δ ε hδ hε d s nC T Ts.card hd hs hT M lam K η hM hlam hK hη hnS
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ t ∈ Ts, hit t ≤ Ts.card * OPT := by
    calc ∑ t ∈ Ts, hit t ≤ ∑ _t ∈ Ts, OPT := Finset.sum_le_sum hsound
      _ = Ts.card * OPT := by rw [Finset.sum_const, nsmul_eq_mul]
  have havg : (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t ≤ OPT := by
    rw [one_div, inv_mul_le_iff₀ hT0]
    exact hsum.trans (mul_le_mul_of_nonneg_right hTsT hOPT)
  -- the slack term is at most δ |C|
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hK0 : 0 ≤ K := by
    rw [hK]; apply div_nonneg _ hε.le
    exact mul_nonneg (mul_nonneg hlam0.le hM0.le) (by linarith)
  have hden : 0 < (d : ℝ) * (s * M + K) := by
    have : 0 < (s : ℝ) * M := by positivity
    positivity
  have hηeq : η * (d * (s * M + K)) = δ * nC := by rw [hη]; field_simp
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hslack : (d : ℝ) * s * β ≤ δ * nC := by
    rw [hβ, ← hηeq]
    have : 0 ≤ η * d * K := by positivity
    nlinarith
  linarith
