-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.gridKernelSum_eq_C_add_alpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:19.974154+00:00
-- url     : https://prove2.me/submissions/6a1212bb-6ca9-42ec-83e6-099c648c559f

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_a4.hex_93.Thm_SquareMaximality_Rectangle_Kernel_kernel_one
import Theorems.hex_7c.hex_22.Thm_SquareMaximality_Rectangle_Kernel_kernel_zero


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution (a : ℕ) :
    gridKernelSum a = C a + alpha := by
  have hsum : C a = ∑ k ∈ Finset.range (a - 1),
      kernel (((k : ℝ) + 1) / (a : ℝ)) := by
    rw [C, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _hk
    congr 2
    norm_num [Nat.cast_add]
    ring
  rw [gridKernelSum, Kernel.kernel_zero, Kernel.kernel_one, ← hsum]
  ring
end SquareMaximality.Rectangle.SharpTrapezoid
