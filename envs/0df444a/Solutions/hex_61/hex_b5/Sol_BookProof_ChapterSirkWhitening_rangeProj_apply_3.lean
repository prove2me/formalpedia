-- Prove2me | solution 3 for BookProof.ChapterSirkWhitening.rangeProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:24.764475+00:00
-- url     : https://prove2.me/submissions/09320d98-493b-45cd-8334-707ac1763888

-- Generated from ChapterSirkWhitening.lean — theorem BookProof.ChapterSirkWhitening.rangeProj_apply
import Mathlib
import Definitions.hex_e8.hex_2b.Def_ChapterSirkWhitening
open BookProof.ChapterSirkWhitening







noncomputable section


open BookProof.ChapterH4

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
theorem solution (V : F →L[ℂ] E) (u : E) :
    rangeProj V u = V (V.adjoint u) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rangeProj; try unfold V.adjoint; first | rfl | simp_all | ring | omega | grind | aesop)
