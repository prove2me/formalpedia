-- Prove2me | solution 2 for Ehrhart.DolbeaultRegularity.complexRealMultiplication_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.917581+00:00
-- url     : https://prove2.me/submissions/fa137871-c5ca-4018-8b5d-4b8565ced0c5

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.DolbeaultRegularity
open Set Function MeasureTheory Filter
open EqualitySaturatingKillingPaths
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution
theorem solution (z : ℂ) (r : ℝ) :
    complexRealMultiplication z r = (r : ℂ) * z := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
