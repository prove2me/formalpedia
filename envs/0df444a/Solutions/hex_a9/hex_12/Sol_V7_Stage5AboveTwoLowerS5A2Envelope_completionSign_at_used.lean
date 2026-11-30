-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_at_used
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:00:17.503794+00:00
-- url     : https://prove2.me/submissions/9510a35a-0090-4f8b-8762-c3cd16d73dfa

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_ab.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sigma_injective_below


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (i : Fin T) :
    completionSign data₁ data₂ (data₂.sigma i.val) =
      data₁.xi i.val * data₂.xi i.val := by
  classical
  unfold completionSign
  rw [dif_pos ⟨i, rfl⟩]
  let j := Classical.choose (show ∃ j : Fin T,
    data₂.sigma j.val = data₂.sigma i.val from ⟨i, rfl⟩)
  have hj := Classical.choose_spec (show ∃ j : Fin T,
    data₂.sigma j.val = data₂.sigma i.val from ⟨i, rfl⟩)
  have hji : j = i := by
    apply Fin.ext
    exact sigma_injective_below data₂ hdistinct₂ j.isLt i.isLt hj
  have hval : (Classical.choose (show ∃ j : Fin T,
      data₂.sigma j.val = data₂.sigma i.val from ⟨i, rfl⟩)).val = i.val := by
    exact congrArg Fin.val hji
  rw [hval]
end V7.Stage5AboveTwoLowerS5A2Envelope
