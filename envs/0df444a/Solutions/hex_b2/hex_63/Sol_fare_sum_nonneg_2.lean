-- Prove2me | solution 2 for fare_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:12.759637+00:00
-- url     : https://prove2.me/submissions/1fd11578-5435-410b-a767-be53cc1cd92a

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy
theorem solution (f : ℕ → ℝ) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.Icc 1 k, |f i| := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
