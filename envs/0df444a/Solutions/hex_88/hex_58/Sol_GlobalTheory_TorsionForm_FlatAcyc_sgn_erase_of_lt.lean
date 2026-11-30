-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.sgn_erase_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:24.211404+00:00
-- url     : https://prove2.me/submissions/edf4277b-af66-4d76-9f47-ffc06947ec20

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hi : i ∈ S) (hij : i < j) :
    sgn j (S.erase i) = -sgn j S := by
  unfold sgn
  have e : (S.erase i).filter (· < j) = (S.filter (· < j)).erase i := by
    ext x; simp [Finset.mem_filter, Finset.mem_erase]; tauto
  have hm : i ∈ S.filter (· < j) := Finset.mem_filter.2 ⟨hi, hij⟩
  have hc := Finset.card_erase_add_one hm
  rw [e, ← hc, pow_succ]; ring
end GlobalTheory.TorsionForm.FlatAcyc
