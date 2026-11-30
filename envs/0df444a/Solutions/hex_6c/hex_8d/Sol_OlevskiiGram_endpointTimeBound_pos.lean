-- Prove2me | solution 1 for OlevskiiGram.endpointTimeBound_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:51:40.416371+00:00
-- url     : https://prove2.me/submissions/d655dc9e-2a39-44fd-b9b7-ada1c2590064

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
theorem _root_.solution {u v : ℝ}
    (hu : |u| < 1) (hv : v ≠ 0) :
    0 < endpointTimeBound u v := by
  by_cases hvpos : 0 < v
  · have hnum : 0 < 1 - u := by
      have hright := (abs_lt.mp hu).2
      linarith
    simp [endpointTimeBound, hvpos, div_pos hnum hvpos]
  · have hvneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hv
    have hnum : -1 - u < 0 := by
      have hleft := (abs_lt.mp hu).1
      linarith
    simp [endpointTimeBound, hvpos, div_pos_of_neg_of_neg hnum hvneg]
end OlevskiiGram
