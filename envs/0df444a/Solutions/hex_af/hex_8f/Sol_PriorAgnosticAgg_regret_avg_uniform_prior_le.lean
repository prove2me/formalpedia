-- Prove2me | solution 1 for PriorAgnosticAgg.regret_avg_uniform_prior_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:38.594288+00:00
-- url     : https://prove2.me/submissions/e098a38a-095b-41e9-974c-b0530b24704c

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_73.hex_da.Thm_PriorAgnosticAgg_binRegret_avg_half_le
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le

universe u

namespace PriorAgnosticAgg

theorem regret_avg_uniform_prior_le' (I : Instance.{u}) (hCI : I.IsCI)
    (hpr : I.law.real {p | p.1 = true} = 1/2) :
    regret (fun x₁ x₂ => (x₁ + x₂) / 2) I ≤ (I.θ₂ - I.θ₁) ^ 2 / 16 := by
  have hf : IsAggFn (fun x₁ x₂ : ℝ => (x₁ + x₂) / 2) := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨h1, h2⟩ := hx₁; obtain ⟨h3, h4⟩ := hx₂
    constructor <;> linarith
  have hfm : Measurable (Function.uncurry (fun x₁ x₂ : ℝ => (x₁ + x₂) / 2)) :=
    (measurable_fst.add measurable_snd).div_const 2
  refine ci_regret_le_of_binRegret_le _ hf hfm I hCI _ ?_
  intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
  rw [hpr]
  exact binRegret_avg_half_le I.θ₁ I.θ₂ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (I : Instance.{u}) (hCI : I.IsCI)
    (hpr : I.law.real {p | p.1 = true} = 1/2) :
    regret (fun x₁ x₂ => (x₁ + x₂) / 2) I ≤ (I.θ₂ - I.θ₁) ^ 2 / 16 :=
  PriorAgnosticAgg.regret_avg_uniform_prior_le' I hCI hpr
