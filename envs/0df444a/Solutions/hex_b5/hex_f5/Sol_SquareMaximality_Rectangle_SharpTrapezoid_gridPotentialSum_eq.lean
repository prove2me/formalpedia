-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.gridPotentialSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:10:22.98243+00:00
-- url     : https://prove2.me/submissions/aabf6cb4-0bcc-44f8-b17a-fef5a15f66a4

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_ea.hex_aa.Thm_SquareMaximality_Rectangle_SharpTrapezoid_halfGridLogSum_eq
import Theorems.hex_31.hex_84.Thm_SquareMaximality_Rectangle_Kernel_kernel_strictMonoOn
import Theorems.hex_7c.hex_22.Thm_SquareMaximality_Rectangle_Kernel_kernel_zero


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution {a : ℕ} (ha : 0 < a) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) :
    gridPotentialSum a y =
      (a : ℝ) * (kernel y - Real.log 2) +
        Real.log (1 - Real.exp ((-2 * kernel y) * (a : ℝ))) := by
  have hymem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have hkpos : 0 < kernel y := by
    rw [← Kernel.kernel_zero]
    exact Kernel.kernel_strictMonoOn
      (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      hymem hy.1
  have hcosh : Real.cosh (kernel y) =
      2 - Real.cos (Real.pi * y) := by
    apply Real.cosh_arcosh
    linarith [Real.cos_le_one (Real.pi * y)]
  have haOne : 1 ≤ a := ha
  have hcast : (((a - 1 : ℕ) : ℝ) + 1) = (a : ℝ) := by
    rw [Nat.cast_sub haOne]
    norm_num
  have hend0 : potential 0 y =
      Real.log (Real.cosh (kernel y) - 1) := by
    unfold potential
    rw [hcosh]
    norm_num
    congr 1
    ring
  have hend1 : potential 1 y =
      Real.log (Real.cosh (kernel y) + 1) := by
    unfold potential
    rw [hcosh, mul_one, Real.cos_pi]
    congr 1
    ring
  have hinterior (k : ℕ) :
      potential (((k : ℝ) + 1) / (a : ℝ)) y =
        Real.log (Real.cosh (kernel y) -
          Real.cos (((k : ℝ) + 1) * Real.pi /
            (((a - 1 : ℕ) : ℝ) + 1))) := by
    unfold potential
    rw [hcosh, hcast]
    congr 1
    rw [show Real.pi * (((k : ℝ) + 1) / (a : ℝ)) =
      ((k : ℝ) + 1) * Real.pi / (a : ℝ) by ring]
    ring
  have hgridHalf : gridPotentialSum a y =
      halfGridLogSum (a - 1) (kernel y) := by
    rw [gridPotentialSum, halfGridLogSum, hend0, hend1]
    apply congrArg (fun t : ℝ =>
      (Real.log (Real.cosh (kernel y) - 1) +
        Real.log (Real.cosh (kernel y) + 1)) / 2 + t)
    apply Finset.sum_congr rfl
    intro k _hk
    exact hinterior k
  rw [hgridHalf, halfGridLogSum_eq (a - 1) hkpos, hcast]
  congr 3
  ring_nf
end SquareMaximality.Rectangle.SharpTrapezoid
