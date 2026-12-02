-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_rationalKernel_eq_arctan_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:51.939399+00:00
-- url     : https://prove2.me/submissions/a41333d4-cfa1-425d-bbec-7f7c6503fd4a

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_82.hex_98.Thm_SquareMaximality_Rectangle_Entropy_rationalKernel_continuous_right
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution {u : ℝ} (hu : u ≠ 0) :
    (∫ v in (0 : ℝ)..1, rationalKernel u v) = Real.arctan u / u := by
  let antiderivative : ℝ → ℝ := fun v => Real.arctan (u * v) / u
  have hbase (v : ℝ) : HasDerivAt (fun t : ℝ => Real.arctan (u * t))
      (u / (1 + (u * v) ^ 2)) v := by
    have hcomp := (Real.hasDerivAt_arctan (u * v)).comp v
      ((hasDerivAt_id v).const_mul u)
    have hcomp' : HasDerivAt (fun t : ℝ => Real.arctan (u * t))
        (1 / (1 + (u * v) ^ 2) * (u * 1)) v :=
      hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _t => rfl)
    apply hcomp'.congr_deriv
    ring
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt antiderivative (rationalKernel u v) v := by
    intro v _hv
    apply ((hbase v).div_const u).congr_deriv
    unfold rationalKernel
    field_simp [hu]
  have hint : IntervalIntegrable (rationalKernel u) volume 0 1 :=
    (rationalKernel_continuous_right u).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [antiderivative, mul_one, mul_zero, Real.arctan_zero, zero_div, sub_zero]
end SquareMaximality.Rectangle.Entropy
