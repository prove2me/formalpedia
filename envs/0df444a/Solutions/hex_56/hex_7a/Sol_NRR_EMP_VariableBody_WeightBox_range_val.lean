-- Prove2me | solution 1 for NRR.EMP.VariableBody.WeightBox.range_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:19.402646+00:00
-- url     : https://prove2.me/submissions/eca7541c-65fc-411a-aa92-e1020a142e08

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Theorems.hex_05.hex_60.Thm_NRR_EMP_VariableBody_WeightBox_valContinuous_apply
attribute [local simp] NRR.EMP.VariableBody.WeightBox.valContinuous_apply

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
namespace NRR.EMP.VariableBody.WeightBox
theorem _root_.solution :
    (Set.range fun w : WeightBox n M => (w : Fin n → ℝ)) = {w : Fin n → ℝ | ∀ i, |w i| ≤ M} := by
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun h => ⟨w, h, rfl⟩⟩
end NRR.EMP.VariableBody.WeightBox
