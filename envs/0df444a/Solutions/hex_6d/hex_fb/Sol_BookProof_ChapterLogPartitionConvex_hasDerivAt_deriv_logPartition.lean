-- Prove2me | solution 1 for BookProof.ChapterLogPartitionConvex.hasDerivAt_deriv_logPartition
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:55:09.243995+00:00
-- url     : https://prove2.me/submissions/87e08fc3-6165-464f-a00c-4d52eaf0984c

-- Generated from ChapterLogPartitionConvex.lean — solution of BookProof.ChapterLogPartitionConvex.hasDerivAt_deriv_logPartition
import Mathlib
import Definitions.hex_06.hex_ee.Def_ChapterLogPartitionConvex
import Theorems.hex_4a.hex_dd.Thm_BookProof_ChapterLogPartitionConvex_deriv_logPartition_eq
import Theorems.hex_70.hex_14.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_meanScore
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

theorem solution (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (deriv fun b : ℝ => logPartition b s) (varScore beta s) beta := by
  rw [deriv_logPartition_eq s i]
  exact hasDerivAt_meanScore beta s i

/-! ## Convexity -/
