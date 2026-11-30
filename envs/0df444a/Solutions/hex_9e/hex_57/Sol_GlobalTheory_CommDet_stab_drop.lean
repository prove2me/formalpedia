-- Prove2me | solution 1 for GlobalTheory.CommDet.stab_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:35.669835+00:00
-- url     : https://prove2.me/submissions/da5c14da-b9c3-4d13-b90f-aad9f71ed221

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
theorem _root_.solution {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hS : Stab C U) (hC : Comm C U) (hc₀ : c₀ ∈ C v) :
    Stab (drop C v) (U.map c₀) := by
  rintro w d hd _ ⟨x, hx, rfl⟩
  by_cases h : w = v
  · rw [h] at hd
    obtain ⟨r, rfl⟩ := drop_self C v hd
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ r (Submodule.mem_map_of_mem hx)
  · rw [drop_ne C v h] at hd
    have e : d (c₀ x) = c₀ (d x) := (hC v w (Ne.symm h) c₀ hc₀ d hd x hx).symm
    rw [e]
    exact Submodule.mem_map_of_mem (hS w d hd x hx)
end GlobalTheory.CommDet
