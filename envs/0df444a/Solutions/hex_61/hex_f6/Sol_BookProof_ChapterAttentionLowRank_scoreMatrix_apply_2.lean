-- Prove2me | solution 2 for BookProof.ChapterAttentionLowRank.scoreMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:56.516605+00:00
-- url     : https://prove2.me/submissions/49009ca4-c9ec-4061-9b40-719ba1f5c88c

-- Generated from ChapterAttentionLowRank.lean — theorem BookProof.ChapterAttentionLowRank.scoreMatrix_apply
import Mathlib
import Definitions.hex_74.hex_45.Def_ChapterAttentionLowRank
open BookProof.ChapterAttentionLowRank


open scoped BigOperators

noncomputable section


variable {m d : ℕ}
theorem solution (Q K : Fin m → Fin d → ℝ) (i j : Fin m) :
    scoreMatrix Q K i j = ∑ a, Q i a * K j a := by 
  rfl
