-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_eigenvalues_antitone_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:47:11.946208+00:00
-- url     : https://prove2.me/submissions/d14a6daa-d55f-44cc-ad9f-546f0bbe0be3

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    Antitone
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)).eigenvalues
          (finrank_euclideanSpace_fin :
            Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)) := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (realSymmetric_isHermitian A hSym)).eigenvalues_antitone finrank_euclideanSpace_fin
end OlevskiiGram
