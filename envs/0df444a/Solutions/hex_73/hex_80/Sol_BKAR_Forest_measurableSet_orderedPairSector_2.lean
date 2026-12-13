-- Prove2me | solution 2 for BKAR.Forest.measurableSet_orderedPairSector
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:45.702529+00:00
-- url     : https://prove2.me/submissions/220b0206-e5f2-4188-9856-6bfd08a502dc

import Mathlib
import Definitions.hex_79.hex_b9.Def_BKAR_CubePartition_SimplexSector_Equiv
import Definitions.hex_08.hex_fc.Def_BKAR_CubePartition_SimplexSector_Pair
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution : MeasurableSet orderedPairSector := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold orderedPairSector; first | fun_prop | continuity | measurability | simp_all | aesop)
