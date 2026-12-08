-- Prove2me | solution 3 for BookProof.ChapterA3.toEuclideanLin_mul4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:07.113989+00:00
-- url     : https://prove2.me/submissions/3d085fc5-004b-4164-babb-b9a2aa683f1b

-- Generated from ChapterPauliCommutant.lean — theorem BookProof.ChapterA3.toEuclideanLin_mul4
import Mathlib
import Definitions.hex_3a.hex_76.Def_ChapterPauliCommutant
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix
theorem solution (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.toEuclideanLin (A * B)
      = (Matrix.toEuclideanLin A) ∘ₗ (Matrix.toEuclideanLin B) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.toEuclideanLin; first | rfl | omega | ring | norm_num | simp_all | grind)
