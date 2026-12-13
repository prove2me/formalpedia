-- Prove2me | solution 2 for Ehrhart.SimplexVolume.measurableSet_splitStandardSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.232383+00:00
-- url     : https://prove2.me/submissions/ffa78642-d6cd-4ba3-8366-d019838a814d

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.SimplexVolume
open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise
theorem solution (n : ℕ) :
    MeasurableSet (splitStandardSimplex n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold splitStandardSimplex; first | fun_prop | continuity | measurability | simp_all | aesop)
