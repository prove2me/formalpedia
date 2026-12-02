-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.theorem1_fare_one_nonneg_of_min_increment_data
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:07.28799+00:00
-- url     : https://prove2.me/submissions/ad2b3b9b-1d3e-4cba-8fec-f7734f9da73f

import Mathlib
import Theorems.hex_a3.hex_b9.Thm_NestedSeatAlloc_IntPolicy_first_fare_positive_of_subdiff_condition
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model

open MeasureTheory ProbabilityTheory
open NestedSeatAlloc.IntPolicy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p) (h20 : SubdiffCondition P X f p) (hmean : ∀ a h, 0 ≤ a → 0 < h → 0 ≤ ∫ ω, (min (a + h) (X 1 ω) - min a (X 1 ω)) / h ∂P ∧ (∫ ω, (min (a + h) (X 1 ω) - min a (X 1 ω)) / h ∂P) ≤ 1) (hquot : ∀ a h, 0 ≤ a → 0 < h → (expRevenue P X f p 1 (a + h) - expRevenue P X f p 1 a) / h = f 1 * ∫ ω, (min (a + h) (X 1 ω) - min a (X 1 ω)) / h ∂P) : 0 ≤ f 1 := by
  exact (first_fare_positive_of_subdiff_condition P X f p hM hp h20).le
