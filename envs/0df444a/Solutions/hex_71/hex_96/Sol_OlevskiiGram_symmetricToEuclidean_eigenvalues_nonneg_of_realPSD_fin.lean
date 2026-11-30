-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:50:14.008554+00:00
-- url     : https://prove2.me/submissions/cb5e0b63-0bba-4536-81dd-e25b9e2d6095

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_33.hex_b1.Thm_OlevskiiGram_realQuadraticForm_euclidean_eq_inner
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
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    ∀ i, 0 ≤ hT.eigenvalues hn i := by
  intro hT hn i
  let y : EuclideanSpace ℝ (Fin (m + 1)) := hT.eigenvectorBasis hn i
  have horth := (orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal) i i
  have hinner_self : inner ℝ y y = 1 := by
    simp [y]
  have hnorm_sq : ‖y‖ ^ 2 = 1 := by
    simpa [real_inner_self_eq_norm_sq] using hinner_self
  have heig : A.toEuclideanLin y = (hT.eigenvalues hn i : ℝ) • y := by
    simp [y, hT.apply_eigenvectorBasis hn i]
  have hquad : realQuadraticForm A (fun j => y j) = hT.eigenvalues hn i := by
    calc
      realQuadraticForm A (fun j => y j)
          = inner ℝ y (A.toEuclideanLin y) :=
            realQuadraticForm_euclidean_eq_inner A y
      _ = inner ℝ y ((hT.eigenvalues hn i : ℝ) • y) := by
            rw [heig]
      _ = hT.eigenvalues hn i := by
            rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm_sq]
            simp
  simpa [hquad] using hPSD (fun j => y j)
end OlevskiiGram
