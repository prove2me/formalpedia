-- Prove2me | solution 2 for BookProof.ChapterBayesInference.posterior_eq_joint_div_evidence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:11.289477+00:00
-- url     : https://prove2.me/submissions/bf27927c-d8db-4c05-88a8-b0420c115a01

-- Generated from ChapterBayesInference.lean — theorem BookProof.ChapterBayesInference.posterior_eq_joint_div_evidence
import Mathlib
import Definitions.hex_54.hex_63.Def_ChapterBayesInference
open BookProof.ChapterBayesInference


open scoped BigOperators


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

variable {prior : X → ℝ} {L : X → Y → ℝ}
theorem solution (y : Y) (x : X) :
    posterior prior L y x = joint prior L x y / evidence prior L y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
