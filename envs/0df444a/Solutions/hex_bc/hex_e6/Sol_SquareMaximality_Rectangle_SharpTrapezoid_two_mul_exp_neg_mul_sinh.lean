-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.two_mul_exp_neg_mul_sinh
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:07:31.492835+00:00
-- url     : https://prove2.me/submissions/308df0bb-7612-45fa-adf8-4fc80464e26d

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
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
theorem _root_.solution (z : ℝ) :
    2 * Real.exp (-z) * Real.sinh z = 1 - Real.exp (-2 * z) := by
  rw [Real.sinh_eq]
  calc
    2 * Real.exp (-z) * ((Real.exp z - Real.exp (-z)) / 2) =
        Real.exp (-z) * Real.exp z - Real.exp (-z) * Real.exp (-z) := by ring
    _ = 1 - Real.exp (-2 * z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
      simp
end SquareMaximality.Rectangle.SharpTrapezoid
