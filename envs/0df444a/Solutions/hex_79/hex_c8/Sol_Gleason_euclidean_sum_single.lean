-- Prove2me | solution 1 for Gleason.euclidean_sum_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:35:51.271575+00:00
-- url     : https://prove2.me/submissions/a48b5363-7e75-4334-be44-5fa6b35906fc

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization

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
omit hq
namespace Gleason.IsQuadraticLike
namespace _root_.Gleason
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) :
    ∑ i, (v i) • (EuclideanSpace.single i (1:ℂ)) = v := by
  ext j
  simp
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_).trans ?_
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
end _root_.Gleason
end Gleason.IsQuadraticLike
