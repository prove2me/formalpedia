-- Prove2me | solution 2 for BookProof.ChapterPvmMeasure.pvmMeasure_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:50.164416+00:00
-- url     : https://prove2.me/submissions/f331eb2d-f966-4f05-b7dd-d7e59ade038a

-- Generated from ChapterPvmMeasure.lean — theorem BookProof.ChapterPvmMeasure.pvmMeasure_eq_zero_iff
import Mathlib
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
open BookProof.ChapterPvmMeasure


open MeasureTheory
open scoped InnerProductSpace


variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (P : Pvm X H)
variable (P : Pvm X H) (ψ : H)
theorem solution {E : Set X} (hE : MeasurableSet E) :
    pvmMeasure P ψ E = 0 ↔ P.p E ψ = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold pvmMeasure; try unfold P.p; first | tauto | simp_all | grind | aesop)
