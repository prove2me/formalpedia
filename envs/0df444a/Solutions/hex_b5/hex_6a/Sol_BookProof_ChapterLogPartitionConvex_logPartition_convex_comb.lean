-- Prove2me | solution 1 for BookProof.ChapterLogPartitionConvex.logPartition_convex_comb
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:37:54.239996+00:00
-- url     : https://prove2.me/submissions/41590eb6-88ee-424f-b5bc-0c2f0962939b

-- Generated from ChapterLogPartitionConvex.lean — solution of BookProof.ChapterLogPartitionConvex.logPartition_convex_comb
import Mathlib
import Definitions.hex_06.hex_ee.Def_ChapterLogPartitionConvex
import Theorems.hex_61.hex_bb.Thm_BookProof_ChapterLogPartitionConvex_convexOn_logPartition
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterLogPartitionConvex



open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (s : Fin m → ℝ) (i : Fin m) (b c t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u = 1) :
    logPartition (t * b + u * c) s ≤ t * logPartition b s + u * logPartition c s := (convexOn_logPartition s i).2 (Set.mem_univ b) (Set.mem_univ c) ht hu htu
