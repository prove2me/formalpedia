-- Prove2me | solution 1 for BookProof.ChapterMaxEntropy.entropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:53:39.920977+00:00
-- url     : https://prove2.me/submissions/7942fa2c-97e4-45f4-9a83-46343c14dde4

-- Generated from ChapterMaxEntropy.lean — solution of BookProof.ChapterMaxEntropy.entropy_nonneg
import Mathlib
import Definitions.hex_a8.hex_4e.Def_ChapterMaxEntropy
import Theorems.hex_0c.hex_35.Thm_BookProof_ChapterMaxEntropy_IsProb_le_one
import Theorems.hex_83.hex_32.Thm_BookProof_ChapterDutchBook_Coherent_nonneg
import Definitions.hex_40.hex_84.Def_ChapterDutchBook
import Definitions.hex_15.hex_3c.Def_ChapterIrreversible
open BookProof.ChapterMaxEntropy



open Real BigOperators Finset


variable {α : Type*} [Fintype α]

variable {α : Type*} [Fintype α]

set_option maxHeartbeats 1000000 in
theorem solution {p : α → ℝ} (hp : IsProb p) : 0 ≤ entropy p := by

  unfold entropy
  apply Finset.sum_nonneg
  intro i _
  exact Real.negMulLog_nonneg (hp.nonneg i) (hp.le_one i)
