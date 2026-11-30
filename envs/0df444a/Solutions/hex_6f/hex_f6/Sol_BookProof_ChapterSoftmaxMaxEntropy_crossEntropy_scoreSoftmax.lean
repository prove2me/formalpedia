-- Prove2me | solution 1 for BookProof.ChapterSoftmaxMaxEntropy.crossEntropy_scoreSoftmax
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:33:22.748692+00:00
-- url     : https://prove2.me/submissions/e62aa401-760f-432b-b58d-779008e58692

-- Generated from ChapterSoftmaxMaxEntropy.lean — solution of BookProof.ChapterSoftmaxMaxEntropy.crossEntropy_scoreSoftmax
import Mathlib
import Definitions.hex_7b.hex_97.Def_ChapterSoftmaxMaxEntropy
import Theorems.hex_ae.hex_8f.Thm_BookProof_ChapterSoftmaxMaxEntropy_log_scoreSoftmax
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterSoftmaxMaxEntropy



open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in

theorem solution (beta : ℝ) (s : Fin m → ℝ) {p : Fin m → ℝ}
    (hpsum : ∑ j, p j = 1) :
    crossEntropy p (scoreSoftmax beta s) = logPartition beta s - beta * ∑ j, p j * s j := by
  have hterm : ∀ j : Fin m, p j * Real.log (scoreSoftmax beta s j)
      = beta * (p j * s j) - logPartition beta s * p j := by
    intro j; rw [log_scoreSoftmax]; ring
  rw [crossEntropy, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hpsum]
  ring

/-! ## The maximum-entropy principle -/
