-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.sgn_erase_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:50.579327+00:00
-- url     : https://prove2.me/submissions/00c61362-1912-4109-b99b-87a473b0b09f

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution {m : ℕ} {i k : Fin m} (hik : i < k) {S : Finset (Fin m)} (hi : i ∈ S) :
    sgn k (S.erase i) = -sgn k S := by
  unfold sgn
  have hm : i ∈ S.filter (· < k) := Finset.mem_filter.2 ⟨hi, hik⟩
  rw [Finset.filter_erase, Finset.card_erase_of_mem hm]
  obtain ⟨c, hc⟩ : ∃ c, (S.filter (· < k)).card = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨i, hm⟩)).symm⟩
  rw [hc, Nat.add_sub_cancel, pow_succ]; ring
end GlobalTheory.TorsionForm.Pullback
