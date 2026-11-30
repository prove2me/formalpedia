-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_diagonalBP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:01.046574+00:00
-- url     : https://prove2.me/submissions/e0d511f1-edfd-49ce-a210-c09e21fd48d7

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_2c.hex_6f.Thm_OlevskiiGram_cubeQuadraticMaximum_from_diagonalBP

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos : Matrix d d ℝ)
    (hsupport : HasPositivePartSupportFunction A Apos)
    (hmodel : HasBallProdromouDiagonalModel A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  rcases cubeQuadraticMaximum_from_diagonalBP A Apos.trace hmodel with
    ⟨x, hcube, hx⟩
  refine ⟨x, hcube, ?_⟩
  intro G hGsym hG
  exact (hsupport.1 G hGsym hG).trans hx
end OlevskiiGram
