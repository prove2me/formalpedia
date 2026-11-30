-- Prove2me | solution 1 for ArcKayles192.PSPACE.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-18T06:20:42.435256+00:00
-- url     : https://prove2.me/submissions/ed1590f0-2fcd-4e24-a38d-d8bf48129439

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete
import Theorems.hex_1a.hex_d7.Thm_ArcKayles192_PSPACE_theorem_1_membership
import Theorems.hex_85.hex_c0.Thm_ArcKayles192_PSPACE_posCNF_pspaceHard
import Theorems.hex_94.hex_4c.Thm_ArcKayles192_PSPACE_theorem_1_reduction
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

open ArcKayles192.PSPACE OptimalQueuingComplexity.Restless

theorem solution : PSPACEComplete GraphInstance.enc arcKayles := by
  refine ⟨theorem_1_membership, fun L hL => ?_⟩
  obtain ⟨f₁, ⟨h₁⟩, e₁⟩ := posCNF_pspaceHard L hL
  obtain ⟨f₂, ⟨h₂⟩, e₂⟩ := theorem_1_reduction
  exact ⟨f₂ ∘ f₁, Turing.TM2ComputableInPolyTime.comp_of_polytime h₁ h₂,
    fun w => (e₁ w).trans (e₂ (f₁ w))⟩
