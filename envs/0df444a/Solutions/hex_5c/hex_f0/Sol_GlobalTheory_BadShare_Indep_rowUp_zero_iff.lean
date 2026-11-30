-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.rowUp_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:06.336425+00:00
-- url     : https://prove2.me/submissions/bbbf4ee8-cbf5-4f08-9707-fde65a2cbcb8

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (h : GG g N) : RowUp 0 h ↔ IsUp g N h :=
  ⟨fun H => ⟨fun a => (H a (Nat.zero_le _)).1, fun a b hb => (H a (Nat.zero_le _)).2 b hb⟩,
    fun H a _ => ⟨H.1 a, fun b hb => H.2 a b hb⟩⟩
end GlobalTheory.BadShare.Indep
