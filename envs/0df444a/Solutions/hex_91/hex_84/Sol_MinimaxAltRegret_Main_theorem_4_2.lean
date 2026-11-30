-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:46.132686+00:00
-- url     : https://prove2.me/submissions/7553a672-260f-4cd2-b010-48ecaa244dea

import Theorems.hex_6e.hex_54.Thm_MinimaxAltRegret_Main_theorem_4_2_optionI
import Theorems.hex_c9.hex_1f.Thm_MinimaxAltRegret_Main_theorem_4_2_optionII

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
  ( (∀ f : ℕ → Point d → ℝ, convexLosses X T f →
      (∀ t ≤ T, continuousAlgorithmI X T f t ∈ X) ∧
      continuousUpperBounds d T (alternatingRegret X T f (continuousAlgorithmI X T f))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : ℕ → Ω → Point d → ℝ) (x : ℕ → Ω → X),
      SampledRun μ X T f x →
      Integrable (fun ω => alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val)) μ ∧
      continuousUpperBounds d T (∫ ω, alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val) ∂μ))) := by
  intro d T hd hT X hX
  exact ⟨fun f hf => theorem_4_2_optionI d T hd hT X hX f hf,
    fun Ω _ μ _ f x h => theorem_4_2_optionII d T hd hT X hX Ω μ f x h⟩
