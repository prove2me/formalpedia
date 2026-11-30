-- Prove2me | solution 1 for OlevskiiGram.hasPositivePartSupportFunction_of_realPSD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:01.424195+00:00
-- url     : https://prove2.me/submissions/d21a82f9-9d7a-456c-b0a9-9875baa2b6e8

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
import Theorems.hex_f2.hex_fa.Thm_OlevskiiGram_realSymmetric_one
import Theorems.hex_03.hex_c9.Thm_OlevskiiGram_realSymmetric_one_sub
import Theorems.hex_86.hex_f3.Thm_OlevskiiGram_realLoewnerBetweenZeroAndOne_one
import Theorems.hex_50.hex_db.Thm_OlevskiiGram_positiveSemidefinite_trace_mul_nonneg

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    RealSymmetric A → RealPSD A → HasPositivePartSupportFunction A A := by
  intro hAsym hApsd
  constructor
  · intro G hGsym hGbetween
    have hnonneg := positiveSemidefinite_trace_mul_nonneg A (1 - G)
      hAsym (realSymmetric_one_sub G hGsym) hApsd hGbetween.2
    have htrace : 0 ≤ A.trace - (A * G).trace := by
      simpa [Matrix.mul_sub] using hnonneg
    linarith
  · exact ⟨1, realSymmetric_one, realLoewnerBetweenZeroAndOne_one, by simp⟩
end OlevskiiGram
