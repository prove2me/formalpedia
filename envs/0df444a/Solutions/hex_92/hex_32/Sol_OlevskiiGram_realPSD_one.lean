-- Prove2me | solution 1 for OlevskiiGram.realPSD_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:29.390318+00:00
-- url     : https://prove2.me/submissions/c18e8f28-748f-4322-a70a-dc726fccde16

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
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n] :
    RealPSD (1 : Matrix n n ℝ) := by
  intro x
  calc
    0 ≤ ∑ i, x i * x i := by
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    _ = realQuadraticForm (1 : Matrix n n ℝ) x := by
      unfold realQuadraticForm
      apply Finset.sum_congr rfl
      intro i _hi
      rw [show (∑ j, (1 : Matrix n n ℝ) i j * x j) = x i by
        simp [Matrix.one_apply]]
end OlevskiiGram
