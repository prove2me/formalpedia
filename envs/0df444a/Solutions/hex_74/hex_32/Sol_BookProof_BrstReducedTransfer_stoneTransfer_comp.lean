-- Prove2me | solution 1 for BookProof.BrstReducedTransfer.stoneTransfer_comp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:32:56.705168+00:00
-- url     : https://prove2.me/submissions/b78e1fdb-2a88-4383-9a29-a3324d910bd2

-- Generated from ChapterBrstReducedTransfer.lean — solution of BookProof.BrstReducedTransfer.stoneTransfer_comp
import Mathlib
import Definitions.hex_e3.hex_b5.Def_ChapterBrstReducedTransfer
import Theorems.hex_51.hex_17.Thm_BookProof_BrstReducedTransfer_transfer_comp
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.BrstReducedTransfer




open BookProof BookProof.ChapterStoneResolvent


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (Om : H →L[ℂ] H)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable (Om : H →L[ℂ] H)
variable {Om}
variable (Om)
variable (U : ℝ → (H →L[ℂ] H)) (hcomm : ∀ (t : ℝ) (y : H), U t (Om y) = Om (U t y))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : UnboundedSelfAdjoint H) (Om : H →L[ℂ] H)
variable (hcomm : ∀ (t : ℝ) (y : H), T.stoneU t (Om y) = Om (T.stoneU t y))

set_option maxHeartbeats 1000000 in
theorem solution (s t : ℝ) :
    (stoneTransfer T Om hcomm s).comp (stoneTransfer T Om hcomm t)
      = stoneTransfer T Om hcomm (s + t) := transfer_comp Om _ hcomm (fun s t x => T.stoneU_apply_stoneU s t x) s t