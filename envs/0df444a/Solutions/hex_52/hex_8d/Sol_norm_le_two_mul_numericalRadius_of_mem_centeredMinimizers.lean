-- Prove2me | solution 1 for norm_le_two_mul_numericalRadius_of_mem_centeredMinimizers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:12:29.660743+00:00
-- url     : https://prove2.me/submissions/706994ea-16b1-47af-bbd0-5abb98620873

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_84.hex_20.Def_Operator_NumericalRange_RadiusAdjoint
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Theorems.hex_00.hex_07.Thm_numericalRadius_one
import Theorems.hex_ec.hex_1f.Thm_numericalRadius_smul_one
import Theorems.hex_e5.hex_5d.Thm_norm_sub_numericalRadius_le_numericalRadius_sub_smul_one
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_ba.hex_94.Thm_numericalRadius_adjoint
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_50.hex_fe.Thm_numericalRange_scalar
import Theorems.hex_fb.hex_77.Thm_numericalRange_zero
attribute [local simp] mem_numericalRange
attribute [local simp] numericalRadiusSeminorm_apply
attribute [local simp] numericalRadius_adjoint
attribute [local simp] numericalRadius_neg
attribute [local simp] numericalRange_scalar
attribute [local simp] numericalRange_zero


attribute [local simp] numericalRadius_one
attribute [local simp] numericalRadius_smul_one

set_option autoImplicit false
open Filter
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Nontrivial E]
theorem _root_.solution
    (A : E →L[ℂ] E) {c : ℂ}
    (hc : c ∈ centeredNumericalRadiusMinimizers A) :
    ‖c‖ ≤ 2 * numericalRadius A := by
  have hmin := hc 0
  simp only [zero_smul, sub_zero] at hmin
  have hcoercive :=
    norm_sub_numericalRadius_le_numericalRadius_sub_smul_one A c
  linarith
