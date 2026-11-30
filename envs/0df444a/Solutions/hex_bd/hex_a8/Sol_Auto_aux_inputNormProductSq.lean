-- Prove2me | solution 1 for Auto.aux_inputNormProductSq
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:22:14.55913+00:00
-- url     : https://prove2.me/submissions/69fa9dc4-1dca-456c-96ba-1e77a2b73c3b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal ^ 2) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  congr 1; funext i
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf i).eLpNorm_ne_top]
