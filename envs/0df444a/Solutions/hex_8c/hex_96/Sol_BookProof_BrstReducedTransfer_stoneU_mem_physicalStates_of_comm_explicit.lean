-- Prove2me | solution 1 for BookProof.BrstReducedTransfer.stoneU_mem_physicalStates_of_comm_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:10.522789+00:00
-- url     : https://prove2.me/submissions/453b2e26-469a-42b9-bd17-2061cb4f8c21

-- Corrected statement of BookProof.BrstReducedTransfer.stoneU_mem_physicalStates.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/ChapterBrstReducedTransfer.lean (Lean 4.28) and timepiece331/BookProof/ChapterBrstReducedTransfer.lean (Lean 4.33.1).
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_e3.hex_b5.Def_ChapterBrstReducedTransfer
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Theorems.hex_63.hex_ab.Thm_BookProof_BrstReducedTransfer_stoneU_mem_physicalStates_inc
open BookProof.BrstReducedTransfer



open BookProof BookProof.ChapterStoneResolvent


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (Om : H →L[ℂ] H)

variable {Om}
variable (Om)
variable (U : ℝ → (H →L[ℂ] H)) (hcomm : ∀ (t : ℝ) (y : H), U t (Om y) = Om (U t y))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H) (Om : H →L[ℂ] H)
variable (hcomm : ∀ (t : ℝ) (y : H), T.stoneU t (Om y) = Om (T.stoneU t y))

theorem solution (hcomm : ∀ (t : ℝ) (y : H), T.stoneU t (Om y) = Om (T.stoneU t y)) (t : ℝ) {x : H} (hx : x ∈ physicalStates Om) : T.stoneU t x ∈ physicalStates Om := by
  exact BookProof.BrstReducedTransfer.stoneU_mem_physicalStates_inc (T := T) (Om := Om) (hcomm := hcomm) (t := t) hx
