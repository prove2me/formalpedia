-- Prove2me | solution 1 for GlobalTheory.ColumnForm.isProj_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:51:06.856134+00:00
-- url     : https://prove2.me/submissions/ebcb3c07-0fb9-4e28-bc19-6d538d76acd0

import Mathlib
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsProjBot
import Theorems.hex_27.hex_29.Thm_GlobalTheory_ColumnForm_isAvg_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColumnForm
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ColumnForm
theorem _root_.solution {X : Type} [AddCommGroup X] (u : Representation ℂ (Multiplicative X) V) :
    IsProj u ⊥ (fun _ => 1) 1 := ⟨isAvg_bot u, fun _ _ => rfl⟩
end GlobalTheory.ColumnForm
