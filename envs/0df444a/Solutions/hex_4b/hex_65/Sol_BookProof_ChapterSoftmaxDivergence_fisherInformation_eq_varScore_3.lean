-- Prove2me | solution 3 for BookProof.ChapterSoftmaxDivergence.fisherInformation_eq_varScore
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:41.572608+00:00
-- url     : https://prove2.me/submissions/ef6a7c88-12cd-41e5-af60-347d9fa88995

-- Generated from ChapterSoftmaxDivergence.lean — theorem BookProof.ChapterSoftmaxDivergence.fisherInformation_eq_varScore
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_46.hex_9b.Def_ChapterSoftmaxDivergence
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterSoftmaxDivergence


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}
theorem solution (beta : ℝ) (s : Fin m → ℝ) :
    fisherInformation beta s = varScore beta s := by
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
  | (try unfold fisherInformation; try unfold beta; try unfold varScore; first | rfl | omega | ring | norm_num | simp_all | grind)
