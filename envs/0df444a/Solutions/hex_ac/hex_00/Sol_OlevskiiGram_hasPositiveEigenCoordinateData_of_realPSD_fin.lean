-- Prove2me | solution 1 for OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:59.473552+00:00
-- url     : https://prove2.me/submissions/9b4ccbd6-9a04-429d-b5b0-bef08dba4ae8

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_dc.hex_35.Thm_OlevskiiGram_realPSD_posSemidef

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
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (hantiEig : Antitone (realSymmetric_isHermitian A hSym).eigenvalues) :
    HasPositiveEigenCoordinateData A A.trace := by
  classical
  have hHerm : A.IsHermitian := realSymmetric_isHermitian A hSym
  have hPos : A.PosSemidef := realPSD_posSemidef A hSym hPSD
  let v : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun i => ⇑(hHerm.eigenvectorBasis i)
  let s : ℕ → ℝ :=
    fun k => if hk : k ≤ m then hHerm.eigenvalues ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  refine ⟨m, v, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have horth := (orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal) i k
    simpa [v, realDot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      mul_comm] using horth
  · intro r j
    have h := congrFun (hHerm.mulVec_eigenvectorBasis r) j
    have hr : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
    simpa [v, s, hr, Matrix.mulVec, dotProduct, Pi.smul_apply] using h
  · have hantiFin : Antitone hHerm.eigenvalues := hantiEig
    intro i k hik
    by_cases hk : k ≤ m
    · have hi : i ≤ m := le_trans hik hk
      have hfin : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) ≤
          ⟨k, Nat.lt_succ_of_le hk⟩ := by
        exact hik
      simpa [s, hi, hk] using hantiFin hfin
    · by_cases hi : i ≤ m
      · have hnonneg : 0 ≤ hHerm.eigenvalues ⟨i, Nat.lt_succ_of_le hi⟩ :=
          hPos.eigenvalues_nonneg ⟨i, Nat.lt_succ_of_le hi⟩
        simpa [s, hi, hk] using hnonneg
      · simp [s, hi, hk]
  · simp [s]
  · have htrace := hHerm.trace_eq_sum_eigenvalues
    rw [htrace]
    apply Finset.sum_congr rfl
    intro i _hi
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    simp [s, hi]
end OlevskiiGram
