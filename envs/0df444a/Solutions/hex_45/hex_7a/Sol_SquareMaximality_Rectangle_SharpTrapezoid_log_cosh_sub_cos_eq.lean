-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.log_cosh_sub_cos_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:53.184459+00:00
-- url     : https://prove2.me/submissions/324d4137-44cd-4f99-882c-37223028bc71

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_02.hex_7f.Thm_SquareMaximality_Rectangle_SharpTrapezoid_norm_circle_sub_exp_sq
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
theorem _root_.solution {z : ℝ} (hz : 0 < z) (φ : ℝ) :
    Real.log (Real.cosh z - Real.cos φ) =
      2 * Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖ -
        Real.log 2 - z := by
  let d : ℝ := ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖
  let b : ℝ := Real.cosh z - Real.cos φ
  have hc : 1 < Real.cosh z := Real.one_lt_cosh.mpr (ne_of_gt hz)
  have hb : 0 < b := by
    dsimp only [b]
    linarith [Real.cos_le_one φ]
  have hdSq : d ^ 2 = 2 * Real.exp z * b := by
    simpa only [d, b] using norm_circle_sub_exp_sq z φ
  have hd : 0 < d := by
    have hrhs : 0 < 2 * Real.exp z * b := by positivity
    have hdnonneg : 0 ≤ d := by dsimp only [d]; positivity
    nlinarith
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have he : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
  have hbne : b ≠ 0 := ne_of_gt hb
  have hlogs := congr_arg Real.log hdSq
  rw [Real.log_pow, Real.log_mul (mul_ne_zero htwo he) hbne,
    Real.log_mul htwo he, Real.log_exp] at hlogs
  change Real.log b = 2 * Real.log d - Real.log 2 - z
  linear_combination -hlogs
end SquareMaximality.Rectangle.SharpTrapezoid
