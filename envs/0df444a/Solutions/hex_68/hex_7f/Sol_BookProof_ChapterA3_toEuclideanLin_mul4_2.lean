-- Prove2me | solution 2 for BookProof.ChapterA3.toEuclideanLin_mul4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:53.180677+00:00
-- url     : https://prove2.me/submissions/da6e2044-a675-4547-834b-ad233ebad689

-- Generated from ChapterPauliCommutant.lean — theorem BookProof.ChapterA3.toEuclideanLin_mul4
import Mathlib
import Definitions.hex_3a.hex_76.Def_ChapterPauliCommutant
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix
theorem solution (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.toEuclideanLin (A * B)
      = (Matrix.toEuclideanLin A) ∘ₗ (Matrix.toEuclideanLin B) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
