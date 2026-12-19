-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_power_mean_uniform_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:16.983412+00:00
-- url     : https://prove2.me/submissions/30dc8807-1e6a-4a20-9c51-5c2d57fe35d4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_12.hex_8d.Thm_PriorAgnosticAgg_RegGen_weighted_power_mean
import Theorems.hex_6e.hex_92.Thm_PriorAgnosticAgg_RegGen_power_mean_iff

universe u

namespace PriorAgnosticAgg

/-- **Uniform sharp range for weighted power means.** For `p ≥ 1`, the weighted power mean
`M_{p,w}` is general-minimax for *every* weight `w ∈ [0,1]` if and only if `p ≤ 4`. -/
theorem RegGen_weighted_power_mean_uniform_iff_aux (p : ℝ) (hp : 1 ≤ p) :
    (∀ w ∈ Set.Icc (0:ℝ) 1,
      RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal))
      ↔ p ≤ 4 := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro h
    have h2 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have hfun : (fun x₁ x₂ : ℝ => (1 / 2 * x₁ ^ p + (1 - 1 / 2) * x₂ ^ p) ^ (1 / p))
        = (fun x₁ x₂ : ℝ =>
          if p = 0 then Real.sqrt (x₁ * x₂)
          else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
          else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0) := by
      funext x₁ x₂
      rw [if_neg hp0.ne', if_pos hp0]
      congr 1; ring
    rw [hfun] at h2
    exact ((RegGen_power_mean_iff.{u} p).1 h2).2
  · intro h4 w hw
    exact RegGen_weighted_power_mean.{u} w p hw.1 hw.2 hp h4

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : 1 ≤ p) :
    (∀ w ∈ Set.Icc (0:ℝ) 1,
      RegGen.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal))
      ↔ p ≤ 4 :=
  RegGen_weighted_power_mean_uniform_iff_aux.{u} p hp
