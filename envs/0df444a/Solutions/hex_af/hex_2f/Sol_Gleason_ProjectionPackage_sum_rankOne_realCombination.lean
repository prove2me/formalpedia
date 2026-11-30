-- Prove2me | solution 1 for Gleason.ProjectionPackage.sum_rankOne_realCombination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:11.179848+00:00
-- url     : https://prove2.me/submissions/53b22b16-a61b-4ce2-b7bb-f36f2a4af52a

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_b1.hex_f6.Thm_Gleason_colMatrix_mul_conjTranspose_of_orthonormalBasis
public import Theorems.hex_c4.hex_f8.Thm_Gleason_sum_vecMulVec_eq_colMatrix_mul
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N))
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    ∑ j, rankOne (realCombination e (b j)) = ∑ i, rankOne (e i) := by
  have hcol : colMatrix (fun j => realCombination e (b j))
      = colMatrix e * (colMatrix b).map ((↑) : ℝ → ℂ) := by
    ext a j
    simp [realCombination, colMatrix_apply, Matrix.mul_apply, mul_comm]
  have hBB : (colMatrix b).map ((↑) : ℝ → ℂ) * ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ = 1 := by
    have h := colMatrix_mul_conjTranspose_of_orthonormalBasis b
    have hmap : (colMatrix b).map ((↑) : ℝ → ℂ) * ((colMatrix b).map ((↑) : ℝ → ℂ))ᴴ
        = (colMatrix b * (colMatrix b)ᴴ).map ((↑) : ℝ → ℂ) := by
      ext i i'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    rw [hmap, h]
    ext i i'
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [show ∑ j, rankOne (realCombination e (b j))
      = colMatrix (fun j => realCombination e (b j))
        * (colMatrix (fun j => realCombination e (b j)))ᴴ from
      sum_vecMulVec_eq_colMatrix_mul _,
    show ∑ i, rankOne (e i) = colMatrix e * (colMatrix e)ᴴ from
      sum_vecMulVec_eq_colMatrix_mul _,
    hcol, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (colMatrix e)ᴴ,
    hBB, Matrix.one_mul]
end Gleason.ProjectionPackage
