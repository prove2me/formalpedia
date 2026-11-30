-- Prove2me | solution 1 for BookProof.ChapterAttentionMasking.maskedSoftmax_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:29:03.338979+00:00
-- url     : https://prove2.me/submissions/c289e255-5467-45d5-9983-639076d08d2c

-- Generated from ChapterAttentionMasking.lean — solution of BookProof.ChapterAttentionMasking.maskedSoftmax_eq_zero_of_not_mem
import Mathlib
import Definitions.hex_59.hex_fc.Def_ChapterAttentionMasking
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
open BookProof.ChapterAttentionMasking



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) {S : Finset (Fin m)}
    {j : Fin m} (hj : j ∉ S) : maskedSoftmax beta s S j = 0 := by

  rw [maskedSoftmax, if_neg hj]
