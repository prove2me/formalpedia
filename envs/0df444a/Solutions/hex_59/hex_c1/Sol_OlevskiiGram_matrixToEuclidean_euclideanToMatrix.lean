-- Prove2me | solution 1 for OlevskiiGram.matrixToEuclidean_euclideanToMatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:40.059582+00:00
-- url     : https://prove2.me/submissions/ec3c0c40-8f9b-40ae-8c63-1c4216c9ed63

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
    {d : Type*} (v : EuclideanSpace ℝ (d × d)) :
    matrixToEuclidean (euclideanToMatrix v) = v := by
  ext ij
  simp [euclideanToMatrix, matrixToEuclidean]
end OlevskiiGram
