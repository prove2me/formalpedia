-- Prove2me | solution 1 for GroundTheory.LocalField.IsCharacter.comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:13:24.842132+00:00
-- url     : https://prove2.me/submissions/3846a64b-6150-4445-a50b-545385234476

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {G : Type*} [Group G]
namespace GroundTheory.LocalField
namespace IsCharacter
theorem _root_.solution {χ : G → ℂ} (hχ : IsCharacter χ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (σ : Representation ℂ G W), σ.character = fun g ↦ χ g⁻¹ := by
  obtain ⟨V, _, _, _, ρ, rfl⟩ := hχ
  exact ⟨Module.Dual ℂ V, inferInstance, inferInstance, inferInstance, ρ.dual,
    funext fun g ↦ char_dual ρ g⟩
end IsCharacter
end GroundTheory.LocalField
