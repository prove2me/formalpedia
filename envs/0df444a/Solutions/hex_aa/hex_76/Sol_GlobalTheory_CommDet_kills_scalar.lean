-- Prove2me | solution 1 for GlobalTheory.CommDet.kills_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:11.701336+00:00
-- url     : https://prove2.me/submissions/ea48fb1c-24c8-47ab-95b4-db32554e0565

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators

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
theorem _root_.solution {U : Submodule ℂ V} (hU : U ≠ ⊥) (r : ℂ) :
    Kills (algebraMap ℂ (Module.End ℂ V) r) U ↔ r = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have := h x hx
    rw [Module.algebraMap_end_apply] at this
    exact (smul_eq_zero.mp this).resolve_right hx0
  · rintro rfl x _
    simp
end GlobalTheory.CommDet
