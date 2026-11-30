-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:07:59.438255+00:00
-- url     : https://prove2.me/submissions/e96849a3-3a32-4072-8682-eb66e1a1de05

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_6f.hex_e1.Thm_Gleason_IsQuadraticLike_sesq_conj_symm
public import Theorems.hex_56.hex_19.Thm_Gleason_IsQuadraticLike_sesq_sum_right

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (e : ι → EuclideanSpace ℂ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) :
    sesq q (∑ i ∈ s, c i • e i) w = ∑ i ∈ s, (starRingEnd ℂ) (c i) * sesq q (e i) w := by
  rw [hq.sesq_conj_symm w (∑ i ∈ s, c i • e i), hq.sesq_sum_right, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact (hq.sesq_conj_symm w (e i)).symm
end Gleason.IsQuadraticLike
