-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_average_prior_known_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:49:33.617474+00:00
-- url     : https://prove2.me/submissions/1dd8cf0b-c779-40d1-b840-67265af4d9a1

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

theorem binRegret_average_prior_known_ge :
    (2599 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      0 1 (22/25) 0 (953/1000) 1 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (2599 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      0 1 (22/25) 0 (953/1000) 1 1 :=
  binRegret_average_prior_known_ge
