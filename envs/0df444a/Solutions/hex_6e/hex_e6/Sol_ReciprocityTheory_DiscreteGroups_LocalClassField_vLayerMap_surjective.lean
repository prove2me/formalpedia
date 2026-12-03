-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.vLayerMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:49:59.349798+00:00
-- url     : https://prove2.me/submissions/b043f226-cb23-4f32-8b16-3cb8608dd9a8

import Theorems.hex_69.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vOn_surjective_of_pos
import Theorems.hex_c7.hex_1c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_toLayer
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsE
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
variable (p : ℕ) [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem solution (he : 0 < eK p L) (h : K ≤ L) [(subG p K L).Normal] :
    Function.Surjective (vLayerMap p K L) := by
  intro z
  obtain ⟨x, hx⟩ := vOn_surjective_of_pos p L he z
  refine ⟨toLayer p (K := K) x, ?_⟩
  exact (vLayerMap_toLayer p h x).trans hx
