-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.act_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:21.569678+00:00
-- url     : https://prove2.me/submissions/8685555a-8fe0-4184-b20a-7a280fdbe15e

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
