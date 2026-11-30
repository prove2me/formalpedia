-- Prove2me | solution 1 for GlobalTheory.CommDet.map_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:15.128385+00:00
-- url     : https://prove2.me/submissions/b4d44b27-fc21-4b56-bd6b-02b4146917c6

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
theorem _root_.solution {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hS : Stab C U) (hc₀ : c₀ ∈ C v) : U.map c₀ ≤ U := by
  rintro _ ⟨x, hx, rfl⟩
  exact hS v c₀ hc₀ x hx
end GlobalTheory.CommDet
