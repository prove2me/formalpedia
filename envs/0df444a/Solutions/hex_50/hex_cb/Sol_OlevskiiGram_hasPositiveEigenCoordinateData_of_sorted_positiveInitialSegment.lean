-- Prove2me | solution 1 for OlevskiiGram.hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:06.177647+00:00
-- url     : https://prove2.me/submissions/27da5fd0-42ae-4890-ac69-961c382a5c54

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_3c.hex_e8.Thm_OlevskiiGram_realDot_euclidean_eq_inner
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
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (τ : ℝ)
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
      τ = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r)) :
    HasPositiveEigenCoordinateData A τ := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (realSymmetric_isHermitian A hSym)
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
    finrank_euclideanSpace_fin
  let embed : Fin (m + 1) → Fin N := Fin.castLE hN
  let v : Fin (m + 1) → Fin N → ℝ :=
    fun i => ⇑(hT.eigenvectorBasis hn (embed i))
  let s : ℕ → ℝ :=
    fun k =>
      if hk : k ≤ m then
        hT.eigenvalues hn (embed ⟨k, Nat.lt_succ_of_le hk⟩)
      else 0
  refine ⟨m, v, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have horth := (orthonormal_iff_ite.mp (hT.eigenvectorBasis hn).orthonormal)
      (embed i) (embed k)
    rw [realDot_euclidean_eq_inner]
    simpa [v, embed, Fin.ext_iff] using horth
  · intro r j
    have hr : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
    have hidx : embed ⟨(r : ℕ), Nat.lt_succ_of_le hr⟩ = embed r := by
      ext
      simp [embed]
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin N) => y j)
      (hT.apply_eigenvectorBasis hn (embed r))
    rw [toEuclideanLin_apply_eq_sum A (hT.eigenvectorBasis hn (embed r)) j] at h
    simpa [v, s, hr, hidx, Pi.smul_apply, smul_eq_mul] using h
  · intro i k hik
    by_cases hk : k ≤ m
    · have hi : i ≤ m := le_trans hik hk
      have hfin : (embed ⟨i, Nat.lt_succ_of_le hi⟩ : Fin N) ≤
          embed ⟨k, Nat.lt_succ_of_le hk⟩ := by
        exact hik
      have hanti := hT.eigenvalues_antitone hn hfin
      simpa [s, hi, hk] using hanti
    · by_cases hi : i ≤ m
      · have hnonneg := hpos ⟨i, Nat.lt_succ_of_le hi⟩
        change 0 ≤ hT.eigenvalues hn
          (Fin.castLE hN (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1))) at hnonneg
        simpa [s, hi, hk, embed] using hnonneg
      · simp [s, hi, hk]
  · simp [s]
  · rw [htrace]
    apply Finset.sum_congr rfl
    intro i _hi
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hidx : embed ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ = Fin.castLE hN i := by
      ext
      simp [embed]
    simp [s, hi, hidx]
end OlevskiiGram
