-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_eq_dotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:28:48.086493+00:00
-- url     : https://prove2.me/submissions/6b7c7dad-2624-4caa-b2a8-6082bd0ca966

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_56.hex_19.Thm_Gleason_IsQuadraticLike_sesq_sum_right
public import Theorems.hex_a7.hex_e6.Thm_Gleason_IsQuadraticLike_sesq_sum_left
public import Theorems.hex_79.hex_c8.Thm_Gleason_euclidean_sum_single

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
namespace Gleason.IsQuadraticLike
theorem _root_.solution (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u v = star (⇑u) ⬝ᵥ (polarMatrix q *ᵥ (⇑v)) := by
  conv_lhs => rw [← euclidean_sum_single u, ← euclidean_sum_single v]
  rw [hq.sesq_sum_left]
  simp only [hq.sesq_sum_right, dotProduct, Pi.star_apply, Matrix.mulVec, polarMatrix,
    Matrix.of_apply, Finset.mul_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
end Gleason.IsQuadraticLike
