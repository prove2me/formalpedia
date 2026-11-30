-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:55:37.640398+00:00
-- url     : https://prove2.me/submissions/505fd808-8137-49ac-9265-d45aec794b7b

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_81.hex_b0.Thm_Gleason_IsQuadraticLike_sesq_zero_right
public import Theorems.hex_c0.hex_1f.Thm_Gleason_IsQuadraticLike_sesq_add_right
public import Theorems.hex_11.hex_16.Thm_Gleason_IsQuadraticLike_sesq_smul_right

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
theorem _root_.solution {ι : Type*} (u : EuclideanSpace ℂ (Fin N)) (s : Finset ι) (c : ι → ℂ)
    (e : ι → EuclideanSpace ℂ (Fin N)) :
    sesq q u (∑ i ∈ s, c i • e i) = ∑ i ∈ s, c i * sesq q u (e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sesq_zero_right]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hq.sesq_add_right, hq.sesq_smul_right, ih]
end Gleason.IsQuadraticLike
