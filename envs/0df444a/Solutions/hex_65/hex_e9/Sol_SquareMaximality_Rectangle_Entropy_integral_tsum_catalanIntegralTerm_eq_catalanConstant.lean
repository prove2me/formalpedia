-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_tsum_catalanIntegralTerm_eq_catalanConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:03.627253+00:00
-- url     : https://prove2.me/submissions/da011f82-ee6e-481b-ac35-1cd03c82d96d

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_da.hex_68.Thm_SquareMaximality_Rectangle_Entropy_catalanIntegralTerm_integrable_restrict
import Theorems.hex_01.hex_71.Thm_SquareMaximality_Rectangle_Entropy_integral_catalanIntegralTerm_restrict
import Theorems.hex_07.hex_77.Thm_SquareMaximality_Rectangle_Entropy_integral_norm_catalanIntegralTerm_restrict
import Theorems.hex_63.hex_dc.Thm_SquareMaximality_Rectangle_Entropy_summable_catalanMagnitudes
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
theorem _root_.solution :
    (∫ u, (∑' n : ℕ, catalanIntegralTerm n u)
      ∂(volume.restrict (Ioc (0 : ℝ) 1))) = catalanConstant := by
  have hnormSum : Summable (fun n : ℕ =>
      ∫ u, ‖catalanIntegralTerm n u‖ ∂(volume.restrict (Ioc (0 : ℝ) 1))) := by
    simpa only [integral_norm_catalanIntegralTerm_restrict] using
      summable_catalanMagnitudes
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm
    catalanIntegralTerm_integrable_restrict hnormSum
  rw [← hsum.tsum_eq, catalanConstant]
  apply tsum_congr
  intro n
  exact integral_catalanIntegralTerm_restrict n
end SquareMaximality.Rectangle.Entropy
