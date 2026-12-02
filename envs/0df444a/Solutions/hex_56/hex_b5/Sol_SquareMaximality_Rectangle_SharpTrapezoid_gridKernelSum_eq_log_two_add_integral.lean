-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.gridKernelSum_eq_log_two_add_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:15:08.74003+00:00
-- url     : https://prove2.me/submissions/5cb1504a-7211-47de-9e06-daa1dadf7cb6

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_fb.hex_55.Thm_SquareMaximality_Rectangle_SharpTrapezoid_potential_intervalIntegrable_right
import Theorems.hex_67.hex_b2.Thm_SquareMaximality_Rectangle_SharpTrapezoid_kernel_eq_log_two_add_integral_potential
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
theorem _root_.solution {a : ℕ} (ha : 0 < a) :
    gridKernelSum a = (a : ℝ) * Real.log 2 +
      ∫ y in (0 : ℝ)..1, gridPotentialSum a y := by
  have haRpos : (0 : ℝ) < a := by exact_mod_cast ha
  have haOne : 1 ≤ a := ha
  have hcast : (((a - 1 : ℕ) : ℝ) + 1) = (a : ℝ) := by
    rw [Nat.cast_sub haOne]
    norm_num
  have hzero := kernel_eq_log_two_add_integral_potential
    (x := (0 : ℝ)) (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hone := kernel_eq_log_two_add_integral_potential
    (x := (1 : ℝ)) (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hnode (k : ℕ) (hk : k ∈ Finset.range (a - 1)) :
      kernel (((k : ℝ) + 1) / (a : ℝ)) = Real.log 2 +
        ∫ y in (0 : ℝ)..1,
          potential (((k : ℝ) + 1) / (a : ℝ)) y := by
    have hklt : k < a - 1 := Finset.mem_range.mp hk
    have hkLe : k + 1 ≤ a := by omega
    have hkLeR : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hkLe
    apply kernel_eq_log_two_add_integral_potential
    constructor
    · positivity
    · exact (div_le_one₀ haRpos).2 hkLeR
  have hsumKernel :
      (∑ k ∈ Finset.range (a - 1),
          kernel (((k : ℝ) + 1) / (a : ℝ))) =
        ∑ k ∈ Finset.range (a - 1),
          (Real.log 2 + ∫ y in (0 : ℝ)..1,
            potential (((k : ℝ) + 1) / (a : ℝ)) y) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hnode k hk
  have hsumInt : IntervalIntegrable
      (fun y : ℝ => ∑ k ∈ Finset.range (a - 1),
        potential (((k : ℝ) + 1) / (a : ℝ)) y) volume 0 1 := by
    have h := IntervalIntegrable.sum (Finset.range (a - 1))
      (fun k _hk => potential_intervalIntegrable_right
        (((k : ℝ) + 1) / (a : ℝ)))
    apply h.congr
    intro y _hy
    simp only [Finset.sum_apply]
  have hgridIntegral :
      (∫ y in (0 : ℝ)..1, gridPotentialSum a y) =
        ((∫ y in (0 : ℝ)..1, potential 0 y) +
          (∫ y in (0 : ℝ)..1, potential 1 y)) / 2 +
        ∑ k ∈ Finset.range (a - 1),
          ∫ y in (0 : ℝ)..1,
            potential (((k : ℝ) + 1) / (a : ℝ)) y := by
    change (∫ y in (0 : ℝ)..1,
      ((potential 0 y + potential 1 y) / 2 +
        ∑ k ∈ Finset.range (a - 1),
          potential (((k : ℝ) + 1) / (a : ℝ)) y)) = _
    rw [
      intervalIntegral.integral_add
        ((potential_intervalIntegrable_right 0).add
          (potential_intervalIntegrable_right 1) |>.div_const 2)
        hsumInt,
      intervalIntegral.integral_div,
      intervalIntegral.integral_add
        (potential_intervalIntegrable_right 0)
        (potential_intervalIntegrable_right 1),
      intervalIntegral.integral_finsetSum]
    intro k _hk
    exact potential_intervalIntegrable_right _
  have hsumConst :
      (∑ _k ∈ Finset.range (a - 1), Real.log 2) =
        ((a - 1 : ℕ) : ℝ) * Real.log 2 := by simp
  calc
    gridKernelSum a =
        ((Real.log 2 + ∫ y in (0 : ℝ)..1, potential 0 y) +
          (Real.log 2 + ∫ y in (0 : ℝ)..1, potential 1 y)) / 2 +
        ∑ k ∈ Finset.range (a - 1),
          (Real.log 2 + ∫ y in (0 : ℝ)..1,
            potential (((k : ℝ) + 1) / (a : ℝ)) y) := by
      rw [gridKernelSum, hzero, hone, hsumKernel]
    _ = (a : ℝ) * Real.log 2 +
        (((∫ y in (0 : ℝ)..1, potential 0 y) +
          (∫ y in (0 : ℝ)..1, potential 1 y)) / 2 +
        ∑ k ∈ Finset.range (a - 1),
          ∫ y in (0 : ℝ)..1,
            potential (((k : ℝ) + 1) / (a : ℝ)) y) := by
      rw [Finset.sum_add_distrib, hsumConst,
        Nat.cast_sub haOne]
      norm_num
      ring
    _ = (a : ℝ) * Real.log 2 +
        ∫ y in (0 : ℝ)..1, gridPotentialSum a y := by
      rw [hgridIntegral]
end SquareMaximality.Rectangle.SharpTrapezoid
