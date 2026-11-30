-- Prove2me | solution 1 for GlobalTheory.CommDet.comm_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:57:29.348586+00:00
-- url     : https://prove2.me/submissions/2adc56cb-e651-452f-a018-e0045c5f110c

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
import Theorems.hex_13.hex_0a.Thm_GlobalTheory_CommDet_drop_ne
import Theorems.hex_fa.hex_21.Thm_GlobalTheory_CommDet_drop_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) {U U' : Submodule ℂ V}
    (hc : Comm C U) (hle : U' ≤ U) : Comm (drop C v) U' := by
  intro w₁ w₂ hw c hc' d hd x hx
  by_cases h1 : w₁ = v
  · rw [h1] at hc'
    obtain ⟨r, rfl⟩ := drop_self C v hc'
    simp [Module.algebraMap_end_apply]
  · by_cases h2 : w₂ = v
    · rw [h2] at hd
      obtain ⟨r, rfl⟩ := drop_self C v hd
      simp [Module.algebraMap_end_apply]
    · rw [drop_ne C v h1] at hc'
      rw [drop_ne C v h2] at hd
      exact hc w₁ w₂ hw c hc' d hd x (hle hx)
end GlobalTheory.CommDet
