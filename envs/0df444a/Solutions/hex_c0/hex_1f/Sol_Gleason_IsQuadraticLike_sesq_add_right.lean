-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:21:51.343905+00:00
-- url     : https://prove2.me/submissions/78fbeec2-9c0c-4c7b-850f-155b5ba7e3c8

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_ff.hex_0d.Thm_Gleason_IsQuadraticLike_polar_add_right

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
theorem _root_.solution (u v w : EuclideanSpace ℂ (Fin N)) :
    sesq q u (v + w) = sesq q u v + sesq q u w := by
  simp only [sesq, smul_add, hq.polar_add_right]
  push_cast
  ring
end Gleason.IsQuadraticLike
