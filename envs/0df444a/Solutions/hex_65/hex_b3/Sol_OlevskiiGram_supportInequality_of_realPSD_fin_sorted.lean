-- Prove2me | solution 1 for OlevskiiGram.supportInequality_of_realPSD_fin_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:48:59.556673+00:00
-- url     : https://prove2.me/submissions/375b77d8-6cd6-4124-bcc7-b728506e580c

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_4f.hex_57.Thm_OlevskiiGram_cubeQuadraticMaximum_of_realPSD_fin_sorted
import Theorems.hex_bd.hex_fe.Thm_OlevskiiGram_hasPositivePartSupportFunction_of_realPSD


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  rcases cubeQuadraticMaximum_of_realPSD_fin_sorted A hSym hPSD with
    ⟨x, hcube, hx⟩
  refine ⟨x, hcube, ?_⟩
  intro G hGsym hGbetween
  exact ((hasPositivePartSupportFunction_of_realPSD A hSym hPSD).1
    G hGsym hGbetween).trans hx
end OlevskiiGram
