-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_average_prior_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:37:40.063172+00:00
-- url     : https://prove2.me/submissions/e407cddf-88e8-42ae-bae5-f8a80831029e

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

theorem binRegret_average_prior_ge :
    (3106 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (9/40) 1 (5/8) (1/4) 1 (3/4) 0 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (3106 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (9/40) 1 (5/8) (1/4) 1 (3/4) 0 :=
  binRegret_average_prior_ge
