-- Prove2me | solution 1 for FoundationsML.ModelSelection.excess_phi_loss_on_disagreement_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:36:03.927604+00:00
-- url     : https://prove2.me/submissions/7d3a0742-c462-4ede-9c5c-af1cfc41c58d

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) (η : X → ℝ) (Φ : ℝ → ℝ)
    (h hΦ : X → ℝ) (hmin : ∀ x v, PhiLossPointwise η Φ x (hΦ x) ≤ PhiLossPointwise η Φ x v)
    (hint : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX)
    (hintΦ : Integrable (fun x => PhiLossPointwise η Φ x (hΦ x)) DX) :
    ∫ x, (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦ x)) *
        (if h x * BayesScore η x ≤ 0 then (1 : ℝ) else 0) ∂DX ≤
      ∫ x, PhiLossPointwise η Φ x (h x) ∂DX - ∫ x, PhiLossPointwise η Φ x (hΦ x) ∂DX := by
  rw [← integral_sub hint hintΦ]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) (hint.sub hintΦ)
    (Filter.Eventually.of_forall fun x => ?_)
  · have := hmin x (h x)
    simp only [Pi.zero_apply]
    split_ifs <;> nlinarith
  · have := hmin x (h x)
    dsimp only
    split_ifs <;> nlinarith
