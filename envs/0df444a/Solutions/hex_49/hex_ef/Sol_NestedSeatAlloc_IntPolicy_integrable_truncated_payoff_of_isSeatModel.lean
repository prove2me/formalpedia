-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.integrable_truncated_payoff_of_isSeatModel
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:37.121315+00:00
-- url     : https://prove2.me/submissions/6e7f65db-07eb-492f-af36-1049263fc278

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy


theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f : ℕ → ℝ)
    (hM : IsSeatModel P X f) (hint : ∀ k ω, ∃ n : ℕ, X k ω = n)
    {k : ℕ} {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Integrable (fun ω => a * min s (X k ω)) P := by
  letI : IsProbabilityMeasure P := hM.isProb
  apply Integrable.of_bound (C := a * s)
  · exact ((measurable_const.min (hM.meas k)).const_mul a).aestronglyMeasurable
  · filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (le_min hs (hM.nonneg k ω)))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
