-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.isOpen_UKi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:21.667525+00:00
-- url     : https://prove2.me/submissions/10d3c162-c443-4f67-a68f-8eaec1af0da1

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
import Theorems.hex_bb.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_UK_of_norm_sub_one_lt
import Theorems.hex_50.hex_92.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_nhds_one_iff
import Theorems.hex_15.hex_ed.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_UKi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (i : ℕ) : IsOpen (UKi p K i : Set Kˣ) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  rw [mem_nhds_one_iff]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨min 1 ((p : ℝ) ^ (- (i : ℝ) / eK p K)), lt_min one_pos (Real.rpow_pos_of_pos hp _), fun x hx => ?_⟩
  exact (mem_UKi_iff p K i x).2 ⟨mem_UK_of_norm_sub_one_lt x (hx.trans_le (min_le_left _ _)),
    (hx.trans_le (min_le_right _ _)).le⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
