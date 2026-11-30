-- Prove2me | solution 1 for OlevskiiGram.realPSD_cfc_of_nonneg_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:34:31.427333+00:00
-- url     : https://prove2.me/submissions/e4f27c17-7b00-4221-8bf0-fb9d16f23da0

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
import Theorems.hex_36.hex_13.Thm_OlevskiiGram_realPSD_of_posSemidef

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) :
    RealPSD ((realSymmetric_isHermitian A hSym).cfc f) := by
  rw [← Matrix.IsHermitian.cfc_eq]
  exact realPSD_of_posSemidef (cfc f A)
    (Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg (A := Matrix n n ℝ) hf))
end OlevskiiGram
