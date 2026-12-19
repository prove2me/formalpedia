-- Prove2me | solution 1 for AutobidInapprox.thm45_revenue_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:03:35.161379+00:00
-- url     : https://prove2.me/submissions/baebe5db-f0b9-4afa-aebe-39ef906d570a

import Mathlib
import Theorems.hex_75.hex_7b.Thm_AutobidInapprox_rev_param_bound

open AutobidInapprox

theorem solution (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K)))
    (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T) (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card)
    (hit : ℕ → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, hit t ≤ OPT)
    (avgRev : ℝ)
    (h16 : avgRev ≤ η * (d * (s * M + K)) + (1 - (Ts.card : ℝ) / T) * nC +
      (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t + 2 * nC / M) :
    avgRev ≤ 3 * δ * nC + OPT := by
  have hpar := rev_param_bound δ ε hδ hε d s nC T Ts.card hd hs hT M lam K η hM hlam hK hη hnS
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ t ∈ Ts, hit t ≤ Ts.card * OPT := by
    calc ∑ t ∈ Ts, hit t ≤ ∑ _t ∈ Ts, OPT := Finset.sum_le_sum hsound
      _ = Ts.card * OPT := by rw [Finset.sum_const, nsmul_eq_mul]
  have havg : (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t ≤ OPT := by
    rw [one_div, inv_mul_le_iff₀ hT0]
    exact hsum.trans (mul_le_mul_of_nonneg_right hTsT hOPT)
  linarith
