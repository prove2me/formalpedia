-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_u1_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:17:24.910253+00:00
-- url     : https://prove2.me/submissions/c05c28cd-60f1-427f-a4b9-ef937d9c0258

import Theorems.hex_39.hex_fd.Thm_DynPrincipalAgent_HJB_example_7_6_u1_lower

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP
open DynPrincipalAgent.HJB

theorem solution (C₀ : ℝ) (hC : 0 < C₀) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧ B ≤ (Mk Λ₀ Λ₁ K).u1 S false 0 x0 := by
  filter_upwards [eventually_ge_atTop (max 1 (exp (2 * B + C₀)))] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨Λ₀, Λ₁, K, hS, hle⟩ := example_7_6_u1_lower C₀ hC n hn1 θ₀ θ₁ h0 h1 S
  refine ⟨Λ₀, Λ₁, K, hS, le_trans ?_ hle⟩
  have he : exp (2 * B + C₀) ≤ n + 4 * exp (-C₀) := by
    have := le_trans (le_max_right _ _) hn
    linarith [exp_pos (-C₀)]
  have hl := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at hl
  linarith
