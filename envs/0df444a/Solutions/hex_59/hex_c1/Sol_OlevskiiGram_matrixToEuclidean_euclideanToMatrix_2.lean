-- Prove2me | solution 2 for OlevskiiGram.matrixToEuclidean_euclideanToMatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:57.092614+00:00
-- url     : https://prove2.me/submissions/fda06dec-1335-40cd-a05d-f5b2e33a80b1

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
theorem solution
    {d : Type*} (v : EuclideanSpace ℝ (d × d)) :
    matrixToEuclidean (euclideanToMatrix v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
