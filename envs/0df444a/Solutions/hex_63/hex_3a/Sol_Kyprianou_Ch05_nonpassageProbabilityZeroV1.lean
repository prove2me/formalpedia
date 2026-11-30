-- Prove2me | solution 1 for Kyprianou.Ch05.nonpassageProbabilityZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:42.159618+00:00
-- url     : https://prove2.me/submissions/d63088c9-a205-45ec-85b2-cc93783dae36

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution (p x c : ℝ) (hp : 0 ≤ p) (hc : 0 < c)
    (hbound : ∀ n : ℕ, p ≤ Real.exp (x-(n : ℝ)*c)) : p = 0 := by
  by_contra hn
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt ((x-Real.log p)/c)
  have hnc : x-Real.log p < (n : ℝ)*c := (div_lt_iff₀ hc).mp hn'
  have hlt : x-(n : ℝ)*c < Real.log p := by linarith
  have h := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log hp'] at h
  exact (not_lt_of_ge (hbound n)) h
