-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.zero_scale_function_is_scale_function
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T14:32:51.413923+00:00
-- url     : https://prove2.me/submissions/8e10de2f-7224-42fd-a17d-7390713e97bd

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The zero scale function of Exercise 10.2 is the q = 0 scale function of the scale function theory. -/
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters)
      (W : Kyprianou.Ch10.Time → ℝ),
      Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
      Kyprianou.Ch10.StageD.IsScaleFunction T 0 W := by
  intro T W h
  unfold Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction at h
  unfold Kyprianou.Ch10.StageD.IsScaleFunction
  refine ⟨h.1, ?_⟩
  intro theta htheta
  have h2 := h.2 theta htheta
  simpa using h2
