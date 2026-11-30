-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.isOpen_normGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:38:16.36232+00:00
-- url     : https://prove2.me/submissions/7cafdb62-7779-4445-bb4c-faaf29e1e4f2

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_81.hex_60.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenA
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Theorems.hex_57.hex_05.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pow_degLK_mem_normGrp
import Theorems.hex_e2.hex_88.Thm_P2M_ReciprocityTheory_DiscreteGroups_LocalClassField_isOpen_range_pow__bbc97363c2ad
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    IsOpen (normGrp p K L : Set Kˣ) :=
  Subgroup.isOpen_mono (by rintro _ ⟨x, rfl⟩; exact pow_degLK_mem_normGrp h x)
    (isOpen_range_pow' hK (degLK_pos hL))
end ReciprocityTheory.DiscreteGroups.LocalClassField
