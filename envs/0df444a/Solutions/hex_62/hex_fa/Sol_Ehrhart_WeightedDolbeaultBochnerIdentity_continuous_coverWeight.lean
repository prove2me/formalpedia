-- Prove2me | solution 1 for Ehrhart.WeightedDolbeaultBochnerIdentity.continuous_coverWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:13.178776+00:00
-- url     : https://prove2.me/submissions/293ebe6a-c34b-4d0c-b878-b95d982462fe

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
namespace Ehrhart.WeightedDolbeaultBochnerIdentity
theorem _root_.solution {n : ℕ}
    {a : TorusCharacters.LogSpace n → ℝ}
    (ha : Continuous a) : Continuous (coverWeight a) := by
  exact Real.continuous_exp.comp ha.neg
end Ehrhart.WeightedDolbeaultBochnerIdentity
