-- Prove2me | solution 1 for OlevskiiGram.isCompact_realUnitCube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:58:40.737652+00:00
-- url     : https://prove2.me/submissions/12f1b09b-d73b-44d7-b86c-3c13d8e9d3f1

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
    {d : Type*} [Fintype d] :
    IsCompact {q : d → ℝ | InRealUnitCube q} := by
  have h : IsCompact {q : d → ℝ | ∀ i, q i ∈ Set.Icc (-1 : ℝ) 1} := by
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  convert h using 1
  ext q
  simp [InRealUnitCube, abs_le]
end OlevskiiGram
