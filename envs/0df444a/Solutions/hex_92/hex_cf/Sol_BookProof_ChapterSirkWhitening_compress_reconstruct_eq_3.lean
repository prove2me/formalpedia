-- Prove2me | solution 3 for BookProof.ChapterSirkWhitening.compress_reconstruct_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:50:45.532248+00:00
-- url     : https://prove2.me/submissions/05f984f3-2419-4785-be73-39d8ad19b6b2

-- Generated from ChapterSirkWhitening.lean — theorem BookProof.ChapterSirkWhitening.compress_reconstruct_eq
import Mathlib
import Definitions.hex_e8.hex_2b.Def_ChapterSirkWhitening
open BookProof.ChapterSirkWhitening







noncomputable section


open BookProof.ChapterH4

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
theorem solution (V : F →L[ℂ] E) (X : E →L[ℂ] E) :
    V.comp ((compress V X).comp V.adjoint) = (rangeProj V).comp (X.comp (rangeProj V)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold V.comp; try unfold compress; try unfold comp; first | rfl | ring | abel | norm_num | simp_all | grind)
