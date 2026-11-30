-- Prove2me | solution 1 for OlevskiiGram.realSymmetric_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:35:12.486861+00:00
-- url     : https://prove2.me/submissions/a0f4174a-2548-4e63-8276-60cc6ea735b8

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
    {n : Type*} (A : Matrix n n ℝ) :
    A.IsHermitian → RealSymmetric A := by
  intro hA i j
  rw [Matrix.IsHermitian] at hA
  have hij := congrFun (congrFun hA i) j
  simpa using hij.symm
end OlevskiiGram
