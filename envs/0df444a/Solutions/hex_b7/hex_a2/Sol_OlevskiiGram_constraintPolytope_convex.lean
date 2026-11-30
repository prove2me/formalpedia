-- Prove2me | solution 1 for OlevskiiGram.constraintPolytope_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:03:31.80342+00:00
-- url     : https://prove2.me/submissions/91045813-ab1a-4312-bb11-2f1ad697968c

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) :
    Convex ℝ (constraintPolytope a) := by
  rw [convex_iff_add_mem]
  intro x hx y hy c d hc hd hcd j
  have hxj : |realDot x (a j)| ≤ 1 := hx j
  have hyj : |realDot y (a j)| ≤ 1 := hy j
  have hlin :
      realDot (c • x + d • y) (a j) =
        c * realDot x (a j) + d * realDot y (a j) := by
    rw [realDot_add, realDot_smul, realDot_smul]
  calc
    |realDot (c • x + d • y) (a j)|
        = |c * realDot x (a j) + d * realDot y (a j)| := by rw [hlin]
    _ ≤ |c * realDot x (a j)| + |d * realDot y (a j)| := abs_add_le _ _
    _ = c * |realDot x (a j)| + d * |realDot y (a j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ c * 1 + d * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hxj hc)
          (mul_le_mul_of_nonneg_left hyj hd)
    _ = 1 := by
        nlinarith
end OlevskiiGram
