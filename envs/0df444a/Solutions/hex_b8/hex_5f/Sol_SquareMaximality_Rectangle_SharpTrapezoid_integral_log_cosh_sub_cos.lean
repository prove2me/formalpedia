-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.integral_log_cosh_sub_cos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:10:38.78426+00:00
-- url     : https://prove2.me/submissions/3f725818-b16a-4671-a326-e7e8c07ed1c1

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_06.hex_94.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_zero_two_pi_log_cosh_sub_cos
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
theorem _root_.solution {z : ℝ} (hz : 0 < z) :
    (∫ φ in (0 : ℝ)..Real.pi,
        Real.log (Real.cosh z - Real.cos φ)) =
      Real.pi * (z - Real.log 2) := by
  have hsecond :
      (∫ φ in Real.pi..2 * Real.pi,
          Real.log (Real.cosh z - Real.cos φ)) =
        ∫ φ in (0 : ℝ)..Real.pi,
          Real.log (Real.cosh z - Real.cos φ) := by
    let g : ℝ → ℝ := fun φ => Real.log (Real.cosh z - Real.cos φ)
    have hsubst := intervalIntegral.integral_comp_sub_left
      (f := g) (a := (0 : ℝ)) (b := Real.pi) (2 * Real.pi)
    have hlo : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hlo, sub_zero] at hsubst
    calc
      (∫ φ in Real.pi..2 * Real.pi,
          Real.log (Real.cosh z - Real.cos φ)) =
          ∫ φ in (0 : ℝ)..Real.pi, g (2 * Real.pi - φ) := by
            exact hsubst.symm
      _ = ∫ φ in (0 : ℝ)..Real.pi,
          Real.log (Real.cosh z - Real.cos φ) := by
            apply intervalIntegral.integral_congr
            intro φ _hφ
            dsimp only [g]
            rw [Real.cos_two_pi_sub]
  have hgcont : Continuous
      (fun φ : ℝ => Real.log (Real.cosh z - Real.cos φ)) := by
    apply Continuous.log
    · fun_prop
    · intro φ
      have hc : 1 < Real.cosh z := Real.one_lt_cosh.mpr (ne_of_gt hz)
      linarith [Real.cos_le_one φ]
  have hfull := integral_zero_two_pi_log_cosh_sub_cos hz
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hgcont.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi)
    (hgcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  rw [hsecond] at hadd
  rw [← hadd] at hfull
  linarith
end SquareMaximality.Rectangle.SharpTrapezoid
