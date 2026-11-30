-- Prove2me | solution 1 for Formalism.ExponentWindows.finrank_sup_iSup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:35:07.337389+00:00
-- url     : https://prove2.me/submissions/fe88860c-6b10-4a27-abdc-36b0fc4e6758

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Theorems.hex_8d.hex_9f.Thm_Formalism_ExponentWindows_finrank_sup_add_finrank_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (m : ℕ) (L : Submodule O (Fin r → O)) (F : ℕ → Submodule O (Fin r → O))
    (Dn : Finset ℕ) (hF : ∀ s ∈ Dn, finrank O (F s) ≤ m) :
    finrank O ↥(L ⊔ ⨆ s ∈ Dn, F s) ≤ finrank O L + m * Dn.card := by
  revert hF
  refine Finset.induction_on Dn ?_ ?_
  · intro _
    have h : (⨆ s ∈ (∅ : Finset ℕ), F s) = ⊥ :=
      eq_bot_iff.2 (iSup₂_le fun s hs => absurd hs (by simp))
    simp only [Finset.card_empty, mul_zero, add_zero]
    (rw [h, sup_bot_eq]) <;> exact le_rfl
  · intro a s ha ih hF
    have ih' := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
    have hFa := hF a (Finset.mem_insert_self a s)
    rw [Finset.iSup_insert, sup_comm (F a), ← sup_assoc]
    have key := finrank_sup_add_finrank_inf (L ⊔ ⨆ t ∈ s, F t) (F a)
    have e : (insert a s).card = s.card + 1 := by
      first
        | exact Finset.card_insert_of_not_mem ha
        | exact Finset.card_insert_of_notMem ha
    rw [e, Nat.mul_succ]
    first | omega | linarith
end Formalism.ExponentWindows
