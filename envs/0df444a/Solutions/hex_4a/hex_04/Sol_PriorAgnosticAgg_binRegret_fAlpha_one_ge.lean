-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_one_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:39.31789+00:00
-- url     : https://prove2.me/submissions/3b73293e-feb8-4d92-8e99-8c71ec388fa0

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

theorem binRegret_fAlpha_one_ge :
    (0.04179 : ℝ) ≤ binRegret (fAlpha 1) (29/100) 1 (14/25) (21/100) 1 (21/100) 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg, fAlpha, Real.rpow_one]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (0.04179 : ℝ) ≤ binRegret (fAlpha 1) (29/100) 1 (14/25) (21/100) 1 (21/100) 1 :=
  binRegret_fAlpha_one_ge
