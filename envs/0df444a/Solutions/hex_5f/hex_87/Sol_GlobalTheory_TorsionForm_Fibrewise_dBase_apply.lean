-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.dBase_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:40.521918+00:00
-- url     : https://prove2.me/submissions/d97bd777-d969-4868-b24b-4a1a0b458679

import Mathlib
import Definitions.hex_b4.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormPoint_049da9a0b6d9fde7
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply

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
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise
theorem _root_.solution (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)) :
    dBase β ψ b w = ∑ j, (d10 ψ b (β j) • wedge (dt g j) w + d01 ψ b (β j) • wedge (dtb g j) w) :=
  rfl
end GlobalTheory.TorsionForm.Fibrewise
