-- Prove2me | solution 2 for StableMatchingBounds.integral_geometric_weight
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:04:32.560077+00:00
-- url     : https://prove2.me/submissions/0d9878ca-7828-463f-b51a-899a2c8960c2

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

end StableMatchingBounds

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution (k : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) =
      2 / ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    (∫ x : ℝ in 0..1, x ^ 2 * (1 - x) ^ k) =
        ∫ x : ℝ in 0..1, (1 - x) ^ 2 * x ^ k := by
      simpa only [sub_self, sub_zero, sub_sub_cancel] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
          (fun x : ℝ => (1 - x) ^ 2 * x ^ k) 1)
    _ = ∫ x : ℝ in 0..1, x ^ k - 2 * x ^ (k + 1) + x ^ (k + 2) := by
      congr 1
      funext x
      rw [show x ^ (k + 2) = x ^ (k + 1) * x by exact pow_succ x (k + 1), pow_succ x k]
      ring
    _ = _ := by
      have hPow (j : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ j) volume 0 1 :=
        (continuous_pow j).intervalIntegrable _ _
      have hMul : IntervalIntegrable (fun x : ℝ => 2 * x ^ (k + 1)) volume 0 1 :=
        (hPow (k + 1)).const_mul 2
      rw [intervalIntegral.integral_add ((hPow k).sub hMul) (hPow (k + 2)),
        intervalIntegral.integral_sub (hPow k) hMul, intervalIntegral.integral_const_mul]
      simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 2 + 1 = k + 3 by ring]
      field_simp
      ring
