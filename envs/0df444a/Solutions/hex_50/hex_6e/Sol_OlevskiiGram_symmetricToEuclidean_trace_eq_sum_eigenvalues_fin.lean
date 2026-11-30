-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_trace_eq_sum_eigenvalues_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:50:42.43253+00:00
-- url     : https://prove2.me/submissions/04c28992-f19b-47d0-9775-a0beb065489f

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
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
    A.trace = ∑ i, hT.eigenvalues hn i := by
  intro hT hn
  have hmatrix_trace :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1))) A.toEuclideanLin =
        A.trace := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp
  calc
    A.trace =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1))) A.toEuclideanLin :=
      hmatrix_trace.symm
    _ = ∑ i, hT.eigenvalues hn i := by
      simpa using hT.trace_eq_sum_eigenvalues hn
end OlevskiiGram
