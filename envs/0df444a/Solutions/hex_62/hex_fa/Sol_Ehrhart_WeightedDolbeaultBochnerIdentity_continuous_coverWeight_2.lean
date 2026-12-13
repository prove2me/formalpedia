-- Prove2me | solution 2 for Ehrhart.WeightedDolbeaultBochnerIdentity.continuous_coverWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:32.059931+00:00
-- url     : https://prove2.me/submissions/8d09d0ab-5e10-4952-8742-195897351a39

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.WeightedDolbeaultBochnerIdentity
open Set MeasureTheory Filter
open EqualitySaturatingKillingPaths
open scoped BigOperators ENNReal ComplexConjugate
theorem solution {n : ℕ}
    {a : TorusCharacters.LogSpace n → ℝ}
    (ha : Continuous a) : Continuous (coverWeight a) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coverWeight; first | fun_prop | continuity | measurability | simp_all | aesop)
