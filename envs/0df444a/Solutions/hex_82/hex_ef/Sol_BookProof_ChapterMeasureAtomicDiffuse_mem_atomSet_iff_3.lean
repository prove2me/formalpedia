-- Prove2me | solution 3 for BookProof.ChapterMeasureAtomicDiffuse.mem_atomSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:04.380484+00:00
-- url     : https://prove2.me/submissions/f9568513-8540-4bcf-8119-c2198acd5bcc

-- Generated from ChapterMeasureAtomicDiffuse.lean — theorem BookProof.ChapterMeasureAtomicDiffuse.mem_atomSet_iff
import Mathlib
import Definitions.hex_58.hex_69.Def_ChapterMeasureAtomicDiffuse
open BookProof.ChapterMeasureAtomicDiffuse


noncomputable section

open MeasureTheory Complex



variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (mu : Measure α)
theorem solution (x : α) : x ∈ atomSet mu ↔ mu {x} ≠ 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold atomSet; first | tauto | simp_all | grind | aesop)
