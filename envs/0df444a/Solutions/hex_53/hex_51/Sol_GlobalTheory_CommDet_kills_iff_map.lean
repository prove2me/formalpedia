-- Prove2me | solution 1 for GlobalTheory.CommDet.kills_iff_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:09.616654+00:00
-- url     : https://prove2.me/submissions/d47be200-dec9-4774-a3b3-928fad147ba9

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
theorem _root_.solution (c : Module.End ℂ V) (U : Submodule ℂ V) :
    Kills c U ↔ U.map c = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp [h x hx]
  · intro h x hx
    have : c x ∈ U.map c := Submodule.mem_map_of_mem hx
    rw [h] at this
    simpa using this
end GlobalTheory.CommDet
