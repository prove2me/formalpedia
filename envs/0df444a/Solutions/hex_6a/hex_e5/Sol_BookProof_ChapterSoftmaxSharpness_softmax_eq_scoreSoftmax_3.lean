-- Prove2me | solution 3 for BookProof.ChapterSoftmaxSharpness.softmax_eq_scoreSoftmax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:51.674477+00:00
-- url     : https://prove2.me/submissions/e398d9f5-a922-4286-8217-ab66f9d61ebc

-- Generated from ChapterSoftmaxSharpness.lean — theorem BookProof.ChapterSoftmaxSharpness.softmax_eq_scoreSoftmax
import Mathlib
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_63.hex_fc.Def_ChapterSoftmaxBorn
open BookProof.ChapterSoftmaxBorn
open BookProof.ChapterSoftmaxSharpness


open scoped BigOperators

noncomputable section


open Filter Topology BookProof.ChapterSoftmaxBorn

variable {n m : ℕ}
theorem solution (beta : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (k : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    softmax beta q k j = scoreSoftmax beta (fun l => inner ℝ q (k l)) j := by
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
  | (try unfold softmax; try unfold beta; try unfold scoreSoftmax; first | rfl | omega | ring | norm_num | simp_all | grind)
