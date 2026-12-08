-- Prove2me | solution 3 for BookProof.ChapterFiniteArithmeticPrior.certainExtension_known
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:14.757792+00:00
-- url     : https://prove2.me/submissions/87c73bf7-2cbd-4a8d-a2f4-782925e5a0b0

-- Generated from ChapterFiniteArithmeticPrior.lean — theorem BookProof.ChapterFiniteArithmeticPrior.certainExtension_known
import Mathlib
import Definitions.hex_bb.hex_8e.Def_ChapterFiniteArithmeticPrior
open BookProof.ChapterFiniteArithmeticPrior
theorem solution {B : ℕ} (A : BoundedArithmetic B) :
    (certainExtension A).known = A := by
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
  | (try unfold certainExtension; try unfold known; first | rfl | omega | ring | norm_num | simp_all | grind)
