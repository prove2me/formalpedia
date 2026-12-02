-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.hasSum_catalanIntegralTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:55.825165+00:00
-- url     : https://prove2.me/submissions/f653a3e7-aea5-48e1-b9b9-b8759c06c4bc

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_87.hex_11.Thm_SquareMaximality_Rectangle_Entropy_integral_rationalKernel_eq_arctan_div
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
theorem _root_.solution {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => catalanIntegralTerm n u)
      (∫ v in (0 : ℝ)..1, rationalKernel u v) := by
  have hnorm : ‖u‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hu0] using hu1
  have hs := (Real.hasSum_arctan hnorm).mul_left u⁻¹
  have hs' : HasSum (fun n : ℕ => catalanIntegralTerm n u)
      (u⁻¹ * Real.arctan u) := by
    have hterms :
        (fun n : ℕ =>
          u⁻¹ * ((-1 : ℝ) ^ n * u ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ))) =
        (fun n : ℕ => catalanIntegralTerm n u) := by
      funext n
      unfold catalanIntegralTerm
      rw [pow_succ]
      field_simp [ne_of_gt hu0]
    rw [← hterms]
    exact hs
  rw [integral_rationalKernel_eq_arctan_div (ne_of_gt hu0)]
  simpa only [div_eq_mul_inv, mul_comm] using hs'
end SquareMaximality.Rectangle.Entropy
