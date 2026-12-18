-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_standard_bayes_known_marginal_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:55:36.983162+00:00
-- url     : https://prove2.me/submissions/f052ae4d-b403-4e47-9484-3ea7b312b69c

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- Standard Bayesian aggregator `g(μ, x₁, x₂)` with the true prior mean `μ = (1-λ)θ₁ + λθ₂`
(known-marginal setting, Table 6). -/
theorem binRegret_standard_bayes_known_marginal_ge :
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 371/1000
    let lam : ℝ := 129/500
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (404 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      θ₁ θ₂ lam 0 1 1 0 := by
  intro θ₁ θ₂ lam μ
  simp only [θ₁, θ₂, lam, μ]
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 371/1000
    let lam : ℝ := 129/500
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (404 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      θ₁ θ₂ lam 0 1 1 0 :=
  binRegret_standard_bayes_known_marginal_ge
