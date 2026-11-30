-- Prove2me | solution 1 for ListReplicableBias.LowerBound.measurableSet_some_image
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:51.96584+00:00
-- url     : https://prove2.me/submissions/b1b86622-c58c-4e2a-b6bf-42de7b8188f7

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

theorem solution {d : ℕ} (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
    MeasurableSet (some '' s : Set (Option (Fin d → ℝ))) := by
  refine ⟨Sum.inl '' s, hs.inl_image, ?_⟩
  ext y
  cases y with
  | none => simp
  | some v => simp
