-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:38:34.261846+00:00
-- url     : https://prove2.me/submissions/3c47439b-ecd6-4ced-8b9d-f1b39a1b546b

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_43.hex_dc.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin_sorted
import Theorems.hex_f9.hex_03.Thm_OlevskiiGram_cubeQuadraticMaximum_from_eigenCoordinateData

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
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x :=
  cubeQuadraticMaximum_from_eigenCoordinateData A A.trace
    (hasPositiveEigenCoordinateData_of_realPSD_fin_sorted A hSym hPSD)
end OlevskiiGram
