-- Prove2me | solution 2 for OlevskiiGram.continuous_realDot_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:52:06.193873+00:00
-- url     : https://prove2.me/submissions/c17ba28f-6e2a-4dc6-a574-456d9762c419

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
theorem solution {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Continuous fun x : ι → ℝ => realDot x y := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
