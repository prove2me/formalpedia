-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.card_pair_castAdd_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:41.544516+00:00
-- url     : https://prove2.me/submissions/f61e1548-57fd-4ba0-b232-3a96dacf307c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution {n : ℕ} (i k : Fin n) :
    ({i.castAdd n, k.natAdd n} : Finset (Fin (n + n))).card = 2 := by
  rw [Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
end GlobalTheory.TorsionForm.OneVec
