-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_cfc_posPart_initialSegment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:46:37.882472+00:00
-- url     : https://prove2.me/submissions/97a6a0e1-dc5d-4ac2-a85c-f76b2c991eb7

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_50.hex_cb.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
import Theorems.hex_cd.hex_3e.Thm_OlevskiiGram_supportInequality_from_upperBound_and_eigenCoordinateData
import Theorems.hex_78.hex_de.Thm_OlevskiiGram_supportUpperBound_cfc_posPart


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (htrace :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r)) :
    ∃ x : Fin N → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin N) (Fin N) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x :=
  supportInequality_from_upperBound_and_eigenCoordinateData A (A⁺).trace
    (supportUpperBound_cfc_posPart A hSym)
    (hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
      hN A hSym (A⁺).trace hpos htrace)
end OlevskiiGram
