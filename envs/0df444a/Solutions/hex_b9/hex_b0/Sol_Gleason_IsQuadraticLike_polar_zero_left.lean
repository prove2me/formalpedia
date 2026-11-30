-- Prove2me | solution 1 for Gleason.IsQuadraticLike.polar_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:31:04.642289+00:00
-- url     : https://prove2.me/submissions/a9e41e6a-bada-46db-8582-8b3938ebf4da

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_1b.hex_33.Thm_Gleason_IsQuadraticLike_neg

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
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : polar q 0 v = 0 := by
  rw [polar, zero_add, zero_sub, hq.neg, sub_self]
end Gleason.IsQuadraticLike
