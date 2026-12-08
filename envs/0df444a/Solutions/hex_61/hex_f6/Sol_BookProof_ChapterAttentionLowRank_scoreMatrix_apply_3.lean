-- Prove2me | solution 3 for BookProof.ChapterAttentionLowRank.scoreMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:39.762161+00:00
-- url     : https://prove2.me/submissions/5361bc19-d3e7-4320-9a6a-f3ba787a87c6

-- Generated from ChapterAttentionLowRank.lean — theorem BookProof.ChapterAttentionLowRank.scoreMatrix_apply
import Mathlib
import Definitions.hex_74.hex_45.Def_ChapterAttentionLowRank
open BookProof.ChapterAttentionLowRank


open scoped BigOperators

noncomputable section


variable {m d : ℕ}
theorem solution (Q K : Fin m → Fin d → ℝ) (i j : Fin m) :
    scoreMatrix Q K i j = ∑ a, Q i a * K j a := by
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
  | (try unfold scoreMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
