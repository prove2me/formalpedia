-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.mem_Obar_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:50.857487+00:00
-- url     : https://prove2.me/submissions/19577c3c-a3a6-49eb-a9ab-02e844691f20

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
variable (p : ℕ) [Fact p.Prime]
variable {p}
theorem solution {x : PadicAlgCl p} : x ∈ Obar p ↔ ‖x‖ ≤ 1 := by 
  exact Iff.rfl
