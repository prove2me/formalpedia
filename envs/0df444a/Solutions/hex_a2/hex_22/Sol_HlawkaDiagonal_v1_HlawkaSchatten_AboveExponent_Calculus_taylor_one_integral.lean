-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.taylor_one_integral
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:54:16.629422+00:00
-- url     : https://prove2.me/submissions/931b58bc-2477-4083-b4e7-7df7cea49efc

import Mathlib.Analysis.Calculus.Taylor

open Set
open scoped ContDiff

theorem solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    f 1 = f 0 + deriv f 0 +
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) t := by
  have hs : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have ht := taylor_integral_remainder (f := f) (n := 1)
    (x₀ := 0) (x := 1) hf.contDiffOn
  have hpoly : taylorWithinEval f 1 (uIcc (0 : ℝ) 1) 0 1 =
      f 0 + deriv f 0 := by
    rw [taylorWithinEval_succ f 0, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      (hf.contDiffAt.of_le (by norm_num)) (by norm_num)]
    simp [iteratedDeriv_one]
  have hi : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ (1 : ℕ) / (1 : ℕ).factorial) •
          iteratedDerivWithin 2 f (uIcc (0 : ℝ) 1) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hf.contDiffAt ht]
    simp [iteratedDeriv_succ, smul_eq_mul]
  rw [hpoly, hi] at ht
  linarith
