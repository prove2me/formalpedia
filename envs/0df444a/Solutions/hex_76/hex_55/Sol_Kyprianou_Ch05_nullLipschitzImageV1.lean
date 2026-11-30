-- Prove2me | solution 1 for Kyprianou.Ch05.nullLipschitzImageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:43:34.749095+00:00
-- url     : https://prove2.me/submissions/ce3d79c7-bfff-48c0-b79c-801b6a1b5581

import Mathlib
import Theorems.hex_8a.hex_4d.Thm_FunctionalInequalities_Analysis_volume_image_eq_zero_of_lipschitzOnWith_readable
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Nullity of a Lipschitz image of a null real set. -/
theorem solution
    (K : Set ℝ) (f : ℝ → ℝ) (L : ℝ≥0)
    (hf : LipschitzOnWith L f K) (hK : volume K = 0) :
    volume (f '' K) = 0 := by
  exact FunctionalInequalities.Analysis.volume_image_eq_zero_of_lipschitzOnWith_readable hf hK

