-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.norm_coe_K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:11.225333+00:00
-- url     : https://prove2.me/submissions/b13e99b6-d11f-4cfe-937e-0629695f46ea

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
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
theorem solution (x : K) : ‖(x : PadicAlgCl p)‖ = ‖x‖ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
