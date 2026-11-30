-- Prove2me | solution 1 for NUS.Bernoulli.markov
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:37.80131+00:00
-- url     : https://prove2.me/submissions/46b24a9f-bb01-40a5-844c-763fe41a2f08

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_82.hex_f1.Thm_NUS_Bernoulli_expect_mono
import Theorems.hex_34.hex_53.Thm_NUS_Bernoulli_expect_const_mul

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (F : (ι → Bool) → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) {a : ℝ} (ha : 0 < a) :
    expect θ (fun ω => if a ≤ F ω then (1 : ℝ) else 0) ≤ expect θ F / a := by
  have h1 : ∀ ω : ι → Bool, (if a ≤ F ω then (1 : ℝ) else 0) ≤ a⁻¹ * F ω := by
    intro ω
    by_cases h : a ≤ F ω
    · rw [if_pos h, ← inv_mul_cancel₀ (ne_of_gt ha)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · rw [if_neg h]
      have := hF ω
      positivity
  calc expect θ (fun ω => if a ≤ F ω then (1 : ℝ) else 0)
      ≤ expect θ (fun ω => a⁻¹ * F ω) := expect_mono hθ0 hθ1 h1
    _ = a⁻¹ * expect θ F := expect_const_mul _ _ _
    _ = expect θ F / a := by rw [inv_mul_eq_div]
end NUS.Bernoulli
