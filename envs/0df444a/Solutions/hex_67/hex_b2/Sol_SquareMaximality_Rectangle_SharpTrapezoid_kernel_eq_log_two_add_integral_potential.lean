-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.kernel_eq_log_two_add_integral_potential
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:12:23.766178+00:00
-- url     : https://prove2.me/submissions/db8b2989-19cd-4699-bcc3-b83dad1eba18

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_b8.hex_5f.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_log_cosh_sub_cos
import Theorems.hex_00.hex_ae.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_log_one_sub_cos
import Theorems.hex_31.hex_84.Thm_SquareMaximality_Rectangle_Kernel_kernel_strictMonoOn
import Theorems.hex_7c.hex_22.Thm_SquareMaximality_Rectangle_Kernel_kernel_zero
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    kernel x = Real.log 2 +
      ∫ y in (0 : ℝ)..1, potential x y := by
  by_cases hxzero : x = 0
  · subst x
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun φ : ℝ => Real.log (1 - Real.cos φ))
      (a := (0 : ℝ)) (b := 1) Real.pi_ne_zero
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    rw [Kernel.kernel_zero]
    simp only [potential, mul_zero, Real.cos_zero]
    norm_num
    rw [hscale, integral_log_one_sub_cos]
    field_simp [Real.pi_ne_zero]
    ring
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxzero)
    have hkpos : 0 < kernel x := by
      rw [← Kernel.kernel_zero]
      exact Kernel.kernel_strictMonoOn
        (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
        hx hxpos
    have hcosh : Real.cosh (kernel x) =
        2 - Real.cos (Real.pi * x) := by
      apply Real.cosh_arcosh
      linarith [Real.cos_le_one (Real.pi * x)]
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun φ : ℝ =>
        Real.log (Real.cosh (kernel x) - Real.cos φ))
      (a := (0 : ℝ)) (b := 1) Real.pi_ne_zero
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    have hpotential :
        (∫ y in (0 : ℝ)..1, potential x y) =
          kernel x - Real.log 2 := by
      change (∫ y in (0 : ℝ)..1,
        Real.log (2 - Real.cos (Real.pi * x) -
          Real.cos (Real.pi * y))) = _
      rw [← hcosh, hscale,
        integral_log_cosh_sub_cos hkpos]
      field_simp [Real.pi_ne_zero]
    rw [hpotential]
    ring
end SquareMaximality.Rectangle.SharpTrapezoid
