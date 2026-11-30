-- Prove2me | solution 1 for OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:57:19.76422+00:00
-- url     : https://prove2.me/submissions/e611fc8f-c9ee-46a4-b5a4-4af1f69cbe2b

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_55.hex_f1.Thm_OlevskiiGram_symmetricToEuclidean_eigenvalues_antitone_fin
import Theorems.hex_4f.hex_ad.Thm_OlevskiiGram_symmetricToEuclidean_eigenvectorBasis_realDot
import Theorems.hex_bf.hex_72.Thm_OlevskiiGram_symmetricToEuclidean_eigenvectorBasis_coord
import Theorems.hex_71.hex_96.Thm_OlevskiiGram_symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin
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
    (htraceSorted :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
        finrank_euclideanSpace_fin
      A.trace = ∑ i, hT.eigenvalues hn i) :
    HasPositiveEigenCoordinateData A A.trace := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (realSymmetric_isHermitian A hSym)
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
    finrank_euclideanSpace_fin
  let v : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun i => ⇑(hT.eigenvectorBasis hn i)
  let s : ℕ → ℝ :=
    fun k => if hk : k ≤ m then hT.eigenvalues hn ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  refine ⟨m, v, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    simpa [v] using symmetricToEuclidean_eigenvectorBasis_realDot A hSym i k
  · intro r j
    have hr : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
    simpa [v, s, hr] using symmetricToEuclidean_eigenvectorBasis_coord A hSym r j
  · intro i k hik
    by_cases hk : k ≤ m
    · have hi : i ≤ m := le_trans hik hk
      have hfin : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) ≤
          ⟨k, Nat.lt_succ_of_le hk⟩ := by
        exact hik
      have hanti :=
        symmetricToEuclidean_eigenvalues_antitone_fin A hSym hfin
      simpa [s, hi, hk] using hanti
    · by_cases hi : i ≤ m
      · have hnonneg :=
          symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin A hSym hPSD
            ⟨i, Nat.lt_succ_of_le hi⟩
        simpa [s, hi, hk] using hnonneg
      · simp [s, hi, hk]
  · simp [s]
  · rw [htraceSorted]
    apply Finset.sum_congr rfl
    intro i _hi
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    simp [s, hi]
end OlevskiiGram
