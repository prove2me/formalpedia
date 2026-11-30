-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:34:46.839132+00:00
-- url     : https://prove2.me/submissions/1a7ddab3-3704-4c7c-8843-d707495edf54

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
theorem _root_.solution (u : EuclideanSpace ℂ (Fin N)) : sesq q u 0 = 0 := by
  simp [sesq, polar]
end Gleason.IsQuadraticLike
