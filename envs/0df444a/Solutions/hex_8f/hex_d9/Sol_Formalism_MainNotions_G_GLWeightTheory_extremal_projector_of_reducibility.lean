-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.extremal_projector_of_reducibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:00:36.286187+00:00
-- url     : https://prove2.me/submissions/0ca9e642-b233-47b9-9c8d-b6b3a6376e7f

import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
import Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
import Theorems.hex_81.hex_08.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_highestWeightSpace_iff
import Theorems.hex_76.hex_0e.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpace_le_hwv_sup_nMinus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : adm5 D) : SimpleRaisingKillsExtremalProjector := by
  intro K V _ _ _ _ _ n E hE mu hmu ord hord T hT x hx a b hab
  obtain ⟨_, h2, h3⟩ := h K V n E hE mu hmu ord hord T hT
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (weightSpace_le_hwv_sup_nMinus D E hE mu hx)
  obtain ⟨hy1, hy2⟩ := mem_highestWeightSpace_iff.1 hy
  rw [map_add, h3 y hy1 hy2, h2 z hz.2 hz.1, add_zero]
  exact hy2 a b (by
    have : (a : ℕ) < (b : ℕ) := by omega
    exact this)
end Formalism.MainNotions.G.GLWeightTheory
