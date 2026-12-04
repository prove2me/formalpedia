-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:45:13.824623+00:00
-- url     : https://prove2.me/submissions/0743b7ac-c9b8-4b2c-8395-74435760c5d1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_09.hex_8c.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM
import Theorems.hex_fc.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
    0 < a0 → 0 ≤ d0 → νH (Set.Iic 0) = 0 →
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH →
    (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) →
    ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
      ∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ := by
  intro a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep
  obtain ⟨σ, hσ0, hσ⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
      (fun θ : ℝ => 1 / κ θ)
      (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM
        a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep)
  exact ⟨σ, hσ0, fun θ hθ => (hσ θ hθ).symm⟩
