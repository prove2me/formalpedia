-- Prove2me | solution 3 for fare_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:24.376557+00:00
-- url     : https://prove2.me/submissions/d48fe15c-8509-4656-beb2-eca81cc0bcda

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy
theorem solution (f : ℕ → ℝ) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.Icc 1 k, |f i| := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold Finset.Icc; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
