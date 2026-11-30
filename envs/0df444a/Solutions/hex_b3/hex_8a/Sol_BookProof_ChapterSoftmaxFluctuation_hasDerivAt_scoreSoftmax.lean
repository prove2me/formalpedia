-- Prove2me | solution 1 for BookProof.ChapterSoftmaxFluctuation.hasDerivAt_scoreSoftmax
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:29:47.910753+00:00
-- url     : https://prove2.me/submissions/ee55b7f7-d784-4c2e-bfe4-e8345c5d7862

-- Generated from ChapterSoftmaxFluctuation.lean — solution of BookProof.ChapterSoftmaxFluctuation.hasDerivAt_scoreSoftmax
import Mathlib
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
import Theorems.hex_ef.hex_90.Thm_BookProof_ChapterSoftmaxFluctuation_partition_pos
import Theorems.hex_bd.hex_a6.Thm_BookProof_ChapterSoftmaxFluctuation_partition_ne_zero
import Theorems.hex_02.hex_b6.Thm_BookProof_ChapterSoftmaxFluctuation_scoreSoftmax_eq_div
import Theorems.hex_72.hex_a3.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_exp_mul
import Theorems.hex_30.hex_94.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_partition
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun b : ℝ => scoreSoftmax b s j)
      (scoreSoftmax beta s j * (s j - meanScore beta s)) beta := by

  have hZ := hasDerivAt_partition beta s
  have hne := partition_ne_zero beta s j
  have hpos := partition_pos beta s j
  have hnum := hasDerivAt_exp_mul beta (s j)
  have h := hnum.div hZ hne
  refine h.congr_deriv ?_
  have hmean : meanScore beta s = (∑ l, s l * Real.exp (beta * s l)) / partition beta s := by
    rw [meanScore, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by
      rw [scoreSoftmax_eq_div, div_mul_eq_mul_div, mul_comm (Real.exp (beta * s l)) (s l)]
  rw [hmean, scoreSoftmax_eq_div]
  field_simp
