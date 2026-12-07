-- Prove2me | solution 2 for BookProof.ChapterMAPNull.map_point_measure_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:44.048664+00:00
-- url     : https://prove2.me/submissions/f6316ec3-425f-4b7a-9ec2-7fbf408e63aa

-- Generated from ChapterMAPNull.lean — theorem BookProof.ChapterMAPNull.map_point_measure_zero
import Mathlib
import Definitions.hex_1e.hex_61.Def_ChapterMAPNull
open BookProof.ChapterMAPNull


open MeasureTheory


variable {α : Type*} [MeasurableSpace α]
theorem solution (μ : Measure α) [NullSingletonClass μ] (mapPoint : α) :
    μ {mapPoint} = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
