-- Prove2me | solution 1 for OlevskiiGram.realQuadraticForm_realSymmPart_eq_average
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:10:14.960886+00:00
-- url     : https://prove2.me/submissions/d06111e0-2a06-435d-a194-78050245d497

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
    {d : Type*} [Fintype d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    realQuadraticForm (realSymmPart A) q =
      (realQuadraticForm A q + realQuadraticForm A.transpose q) / 2 := by
  simp [realQuadraticForm, realSymmPart, add_mul, mul_add, div_eq_mul_inv,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  ring_nf
end OlevskiiGram
