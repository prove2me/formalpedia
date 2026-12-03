-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vK_surjective_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:02.45492+00:00
-- url     : https://prove2.me/submissions/42fd63f8-0baa-48cc-b49e-992668f5cd2b

import Theorems.hex_69.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective_of_pos
import Theorems.hex_fb.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_unitOf
import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem solution (he : 0 < eK p K) : Function.Surjective (vK p K) := by
  intro z
  obtain ⟨x, hx⟩ := vOn_surjective_of_pos p K he z
  exact ⟨unitOf p K x, (vK_unitOf p K x).trans hx⟩
