-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_realDot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:49:05.048567+00:00
-- url     : https://prove2.me/submissions/ddbc717b-7b28-49d6-8108-555392fbd05a

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_3c.hex_e8.Thm_OlevskiiGram_realDot_euclidean_eq_inner

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    ∀ i k,
      realDot (fun j => (hT.eigenvectorBasis hn i) j)
        (fun j => (hT.eigenvectorBasis hn k) j) =
        if i = k then 1 else 0 := by
  intro hT hn i k
  have horth := (orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal) i k
  rw [realDot_euclidean_eq_inner]
  exact horth
end OlevskiiGram
