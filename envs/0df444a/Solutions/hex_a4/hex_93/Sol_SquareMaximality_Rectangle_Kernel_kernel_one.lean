-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:57:02.947208+00:00
-- url     : https://prove2.me/submissions/2756484e-19a1-4b2c-a0c1-f4533da4d005

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution : kernel 1 = 2 * alpha := by
  have hcosh : Real.cosh (2 * alpha) = 3 := by
    rw [Real.cosh_two_mul]
    simp [alpha]
    norm_num
  have ha : 0 ≤ 2 * alpha := mul_nonneg (by norm_num) alpha_pos.le
  calc
    kernel 1 = Real.arcosh 3 := by norm_num [kernel]
    _ = Real.arcosh (Real.cosh (2 * alpha)) := by rw [hcosh]
    _ = 2 * alpha := Real.arcosh_cosh ha
end SquareMaximality.Rectangle.Kernel
