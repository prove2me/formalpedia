-- Prove2me | solution 2 for BookProof.ChapterE4.cond_prob_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:02.758949+00:00
-- url     : https://prove2.me/submissions/92642166-6ba5-4f2c-abf0-453fe495997f

-- Generated from ChapterE4.lean — theorem BookProof.ChapterE4.cond_prob_sum
import Mathlib
import Definitions.hex_4a.hex_df.Def_ChapterE4
open BookProof.ChapterE4


open scoped BigOperators
theorem solution (θ : ℕ → ℝ) (s : ℕ) :
    Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
