-- Prove2me | solution 1 for Formalism.IndefR.Bridge.mem_stab_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:56.384166+00:00
-- url     : https://prove2.me/submissions/9146390d-755f-402d-a015-19ec81b47da3

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Formalism.IndefR.Bridge
theorem _root_.solution (J : Subgroup G) (y : G) (γ : Γ) (k : J) (δ : Γ) :
    δ ∈ stab ι J (ι γ * y * k) ↔ γ⁻¹ * δ * γ ∈ stab ι J y := by
  rw [mem_stab, mem_stab, map_mul ι, map_mul ι, map_inv]
  have e : (ι γ * y * (k : G))⁻¹ * ι δ * (ι γ * y * (k : G)) =
      (k : G)⁻¹ * (y⁻¹ * ((ι γ)⁻¹ * ι δ * ι γ) * y) * (k : G) := by group
  rw [e]
  constructor
  · intro h
    have e2 : y⁻¹ * ((ι γ)⁻¹ * ι δ * ι γ) * y =
        (k : G) * ((k : G)⁻¹ * (y⁻¹ * ((ι γ)⁻¹ * ι δ * ι γ) * y) * (k : G)) * (k : G)⁻¹ := by group
    rw [e2]
    exact J.mul_mem (J.mul_mem k.2 h) (J.inv_mem k.2)
  · intro h
    exact J.mul_mem (J.mul_mem (J.inv_mem k.2) h) k.2
end Formalism.IndefR.Bridge
