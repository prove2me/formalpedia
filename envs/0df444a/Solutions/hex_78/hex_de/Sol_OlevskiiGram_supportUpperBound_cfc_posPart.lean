-- Prove2me | solution 1 for OlevskiiGram.supportUpperBound_cfc_posPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:37.475469+00:00
-- url     : https://prove2.me/submissions/76c8886c-6473-4038-a717-382f0c9dfd36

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
import Theorems.hex_6d.hex_e6.Thm_OlevskiiGram_realSymmetric_of_isHermitian
import Theorems.hex_36.hex_13.Thm_OlevskiiGram_realPSD_of_posSemidef
import Theorems.hex_f3.hex_db.Thm_OlevskiiGram_supportUpperBound_of_posNegDecomposition

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) :
    ∀ G : Matrix n n ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ (A⁺).trace :=
  supportUpperBound_of_posNegDecomposition A A⁺ A⁻
    (by simpa using (CFC.posPart_sub_negPart A
      (realSymmetric_isHermitian A hSym)).symm)
    (by
      apply realSymmetric_of_isHermitian
      exact (CFC.posPart_nonneg A).isSelfAdjoint)
    (by
      apply realSymmetric_of_isHermitian
      exact (CFC.negPart_nonneg A).isSelfAdjoint)
    (realPSD_of_posSemidef A⁺
      (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)))
    (realPSD_of_posSemidef A⁻
      (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)))
end OlevskiiGram
