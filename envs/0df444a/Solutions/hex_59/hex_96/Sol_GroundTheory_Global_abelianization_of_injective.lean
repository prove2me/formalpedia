-- Prove2me | solution 1 for GroundTheory.Global.abelianization_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:27.732278+00:00
-- url     : https://prove2.me/submissions/b131f95c-b316-40fe-a884-53902ecd9194

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace GroundTheory.Global
theorem _root_.solution {Γ : Type*} [Group Γ] [IsMulCommutative Γ] :
    Function.Injective (Abelianization.of : Γ →* Abelianization Γ) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h : g ∈ commutator Γ := by
    rw [← Abelianization.ker_of]
    exact hg
  rw [commutator, Subgroup.commutator_eq_bot_iff_le_centralizer.2
    (fun x _ y _ ↦ mul_comm' y x)] at h
  exact h
end GroundTheory.Global
