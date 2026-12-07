-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.act_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:58.931693+00:00
-- url     : https://prove2.me/submissions/df83db42-02a9-476c-a106-839e4f5a663f

import Mathlib
import Definitions.hex_02.hex_9d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandA
import Definitions.hex_88.hex_08.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt
open Finset
variable {R : Type*} [Field R] {G : Type*} [Group G] [Fintype G] [MulSemiringAction G R]
theorem solution (g : G) (u : Rˣ) : ((act g u : Rˣ) : R) = g • (u : R) := by 
  rfl
