-- Prove2me | solution 2 for BookProof.ChapterFiniteArithmeticPrior.certainExtension_known
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:41.618255+00:00
-- url     : https://prove2.me/submissions/b9bf167b-51e8-47da-b77b-02bad74db469

-- Generated from ChapterFiniteArithmeticPrior.lean — theorem BookProof.ChapterFiniteArithmeticPrior.certainExtension_known
import Mathlib
import Definitions.hex_bb.hex_8e.Def_ChapterFiniteArithmeticPrior
open BookProof.ChapterFiniteArithmeticPrior
theorem solution {B : ℕ} (A : BoundedArithmetic B) :
    (certainExtension A).known = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
