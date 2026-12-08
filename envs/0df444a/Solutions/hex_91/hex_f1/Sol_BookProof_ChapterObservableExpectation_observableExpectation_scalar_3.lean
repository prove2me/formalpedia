-- Prove2me | solution 3 for BookProof.ChapterObservableExpectation.observableExpectation_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:55.342502+00:00
-- url     : https://prove2.me/submissions/1eef02cc-682b-4ff9-a45e-337cfa4b4362

-- Generated from ChapterObservableExpectation.lean — theorem BookProof.ChapterObservableExpectation.observableExpectation_scalar
import Definitions.hex_63.hex_fc.Def_ChapterSoftmaxBorn
import Mathlib
import Definitions.hex_72.hex_c8.Def_ChapterObservableExpectation
open BookProof.ChapterObservableExpectation


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxBorn

variable {m n : ℕ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem solution (p v : Fin m → ℝ) :
    observableExpectation p v = ∑ j, p j * v j := by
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
  | (try unfold observableExpectation; first | rfl | omega | ring | norm_num | simp_all | grind)
