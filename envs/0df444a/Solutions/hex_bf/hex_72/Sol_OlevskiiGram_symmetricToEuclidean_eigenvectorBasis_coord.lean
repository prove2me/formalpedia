-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:49:15.698961+00:00
-- url     : https://prove2.me/submissions/dec2585a-4d36-43e0-b3f7-f7de59f9c2d3

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_49.hex_0a.Thm_OlevskiiGram_toEuclideanLin_apply_eq_sum
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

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
    ∀ r j,
      (∑ k, A j k * (hT.eigenvectorBasis hn r) k) =
        hT.eigenvalues hn r * (hT.eigenvectorBasis hn r) j := by
  intro hT hn r j
  have h := congrArg (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y j)
    (hT.apply_eigenvectorBasis hn r)
  rw [toEuclideanLin_apply_eq_sum A (hT.eigenvectorBasis hn r) j] at h
  simpa [Pi.smul_apply, smul_eq_mul] using h
end OlevskiiGram
