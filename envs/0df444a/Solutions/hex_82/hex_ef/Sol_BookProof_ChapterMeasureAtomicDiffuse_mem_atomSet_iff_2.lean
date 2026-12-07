-- Prove2me | solution 2 for BookProof.ChapterMeasureAtomicDiffuse.mem_atomSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:49.909314+00:00
-- url     : https://prove2.me/submissions/3ba96c47-00fd-4463-9642-c0b90eb0038e

-- Generated from ChapterMeasureAtomicDiffuse.lean — theorem BookProof.ChapterMeasureAtomicDiffuse.mem_atomSet_iff
import Mathlib
import Definitions.hex_58.hex_69.Def_ChapterMeasureAtomicDiffuse
open BookProof.ChapterMeasureAtomicDiffuse


noncomputable section

open MeasureTheory Complex



variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (mu : Measure α)
theorem solution (x : α) : x ∈ atomSet mu ↔ mu {x} ≠ 0 := by 
  exact Iff.rfl
