-- Prove2me | solution 1 for OlevskiiGram.activeConstraint_stays_active_along_annihilating_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:54:14.445251+00:00
-- url     : https://prove2.me/submissions/6c4b83a2-9403-4f0a-b693-75b6b1e1d6a6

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
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ) (x h : n → ℝ)
    (hh : ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0)
    {j : ι} (hj : |realDot x (a j)| = 1) (t : ℝ) :
    |realDot (x + t • h) (a j)| = 1 := by
  have hdot : realDot (x + t • h) (a j) = realDot x (a j) := by
    rw [realDot_add, realDot_smul, hh j hj]
    ring
  rw [hdot, hj]
end OlevskiiGram
