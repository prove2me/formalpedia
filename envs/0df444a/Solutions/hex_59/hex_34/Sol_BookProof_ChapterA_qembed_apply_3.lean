-- Prove2me | solution 3 for BookProof.ChapterA.qembed_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:13:30.152485+00:00
-- url     : https://prove2.me/submissions/3bd1d787-6dbe-4777-a563-7df5bf0e4f3c

-- Generated from ChapterA2c.lean — theorem BookProof.ChapterA.qembed_apply
import Mathlib
import Definitions.hex_08.hex_c0.Def_ChapterA2c
import Definitions.hex_3e.hex_64.Def_ChapterA1
import Definitions.hex_79.hex_42.Def_ChapterA
open BookProof.ChapterA
open BookProof.ChapterA


open scoped ComplexConjugate InnerProductSpace Quaternion


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem solution (θ : AntiUnitary V) (hθ : ∀ x, θ (θ x) = -x) (q : Quaternion ℝ) :
    qembed θ hθ q
      = algebraMap ℝ (V →L[ℝ] V) q.re + q.imI • mulI + q.imJ • thetaR θ
        + q.imK • (mulI * thetaR θ) := by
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
  | (try unfold qembed; try unfold algebraMap; try unfold q.re; first | rfl | simp_all | ring | omega | grind | aesop)
