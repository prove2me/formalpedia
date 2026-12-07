-- Prove2me | solution 2 for BookProof.ChapterAttentionMarkov.l1dist_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:40.348948+00:00
-- url     : https://prove2.me/submissions/4cddc7e9-0723-4c75-b000-1bc6ba1be711

-- Generated from ChapterAttentionMarkov.lean — theorem BookProof.ChapterAttentionMarkov.l1dist_nonneg
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_b5.hex_45.Def_ChapterAttentionMarkov
open BookProof.ChapterAttentionMarkov


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}
theorem solution (p q : Fin m → ℝ) : 0 ≤ l1dist p q := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
