-- Prove2me | solution 1 for Gleason.isFrameFunction_quadForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:01.91616+00:00
-- url     : https://prove2.me/submissions/5623806e-5318-448b-8925-fe13659199a9

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_37.hex_bd.Thm_Gleason_dotProduct_mulVec_eq_trace
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_b1.hex_f6.Thm_Gleason_colMatrix_mul_conjTranspose_of_orthonormalBasis
public import Theorems.hex_c4.hex_f8.Thm_Gleason_sum_vecMulVec_eq_colMatrix_mul
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.coe_orthonormalBasisOfTriple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsFrameFunction ℝ (fun s : EuclideanSpace ℝ (Fin 3) => ⇑s ⬝ᵥ (A *ᵥ ⇑s)) A.trace := by
  intro b
  simp only [dotProduct_mulVec_eq_trace]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have h : ∑ i, vecMulVec (⇑(b i)) (⇑(b i)) = 1 := by
    have := sum_vecMulVec_eq_colMatrix_mul (𝕜 := ℝ) b
    simp only [star_trivial] at this
    rw [this, colMatrix_mul_conjTranspose_of_orthonormalBasis]
  rw [h, Matrix.mul_one]
end Gleason
