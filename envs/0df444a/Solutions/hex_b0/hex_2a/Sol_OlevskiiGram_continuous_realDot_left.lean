-- Prove2me | solution 1 for OlevskiiGram.continuous_realDot_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:47:03.544133+00:00
-- url     : https://prove2.me/submissions/121f5478-ac48-446a-b24a-58a10a725b6e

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
theorem _root_.solution {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Continuous fun x : ι → ℝ => realDot x y := by
  unfold realDot
  fun_prop
end OlevskiiGram
