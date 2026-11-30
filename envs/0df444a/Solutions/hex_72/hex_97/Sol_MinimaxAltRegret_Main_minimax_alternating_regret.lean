-- Prove2me | solution 1 for MinimaxAltRegret.Main.minimax_alternating_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:57:21.287855+00:00
-- url     : https://prove2.me/submissions/d8dc7122-c142-4ecc-b513-a502c1664fa8

import Theorems.hex_4e.hex_47.Thm_MinimaxAltRegret_Main_theorem_3_1
import Theorems.hex_6b.hex_95.Thm_MinimaxAltRegret_Main_theorem_3_3
import Theorems.hex_84.hex_b4.Thm_MinimaxAltRegret_Main_theorem_4_1
import Theorems.hex_91.hex_84.Thm_MinimaxAltRegret_Main_theorem_4_2

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

open MinimaxAltRegret.Main in
theorem solution :
  (∀ (d T : ℕ), 2 ≤ d → Real.log (d : ℝ) / Real.log 2 ≤ (T : ℝ) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (learner : HistoryLearner (ExpertAction d) (ExpertVector d) Ω),
    ∃ ℓ : ℕ → ExpertVector d, expertLosses d T ℓ ∧
      Integrable (fun ω => expertRegret T ℓ
        (fun t => (response learner ℓ t ω).val)) μ ∧
      (⌊Real.log (d : ℝ) / Real.log 2⌋ : ℤ) ≤
        ∫ ω, expertRegret T ℓ (fun t => (response learner ℓ t ω).val) ∂μ) ∧
  (∀ (d T : ℕ), 0 < d → 0 < T → ∀ ℓ : ℕ → ExpertVector d,
  expertLosses d T ℓ → expertRegret T ℓ (expertAlgorithm T ℓ) ≤ 10*Real.log (d : ℝ)) ∧
  (0 < ocoConstant ∧ ∀ (d T : ℕ), 2 ≤ d → 1 ≤ T →
  ∃ X : Set (Point d), X = hardDomain d T ∧ convexBody X ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (learner : HistoryLearner X (Point d → ℝ) Ω),
      ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
        Integrable (fun ω => alternatingRegret X T f
          (fun t => (response learner f t ω).val)) μ ∧
        ocoConstant*(d : ℝ)*Real.log (1+(T : ℝ)/(d : ℝ)) ≤
          ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ) ∧
  (∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
  ( (∀ f : ℕ → Point d → ℝ, convexLosses X T f →
      (∀ t ≤ T, continuousAlgorithmI X T f t ∈ X) ∧
      continuousUpperBounds d T (alternatingRegret X T f (continuousAlgorithmI X T f))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : ℕ → Ω → Point d → ℝ) (x : ℕ → Ω → X),
      SampledRun μ X T f x →
      Integrable (fun ω => alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val)) μ ∧
      continuousUpperBounds d T (∫ ω, alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val) ∂μ)))) :=
  ⟨theorem_3_1, theorem_3_3, theorem_4_1, theorem_4_2⟩
