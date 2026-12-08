-- Prove2me | solution 2 for BookProof.ChapterSoftmaxSharpness.softmax_eq_scoreSoftmax
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:47:04.887711+00:00
-- url     : https://prove2.me/submissions/c1e3dfaa-e537-491e-ab22-4376179c515a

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
  first | rfl | exact Iff.rfl | (ext; rfl)
