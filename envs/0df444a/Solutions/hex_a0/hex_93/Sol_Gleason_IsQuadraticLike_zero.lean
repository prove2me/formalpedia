-- Prove2me | solution 1 for Gleason.IsQuadraticLike.zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:26:18.531673+00:00
-- url     : https://prove2.me/submissions/68b2ed7b-e51d-4ed6-b7d9-37586bfc200b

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
namespace Gleason.IsQuadraticLike
theorem _root_.solution : q 0 = 0 := by
  have h := hq.smul 0 0
  simpa using h
end Gleason.IsQuadraticLike
