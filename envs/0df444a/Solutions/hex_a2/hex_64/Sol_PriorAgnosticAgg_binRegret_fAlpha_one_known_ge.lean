-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_one_known_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:33.440064+00:00
-- url     : https://prove2.me/submissions/49424d10-113c-43d8-ac3b-2b4ca0eabc7c

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

theorem binRegret_fAlpha_one_known_ge :
    (0.03817 : ℝ) ≤ binRegret (fAlpha 1) 0 1 (17/20) 0 (21/25) 0 (6/25) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg, fAlpha, Real.rpow_one]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (0.03817 : ℝ) ≤ binRegret (fAlpha 1) 0 1 (17/20) 0 (21/25) 0 (6/25) :=
  binRegret_fAlpha_one_known_ge
