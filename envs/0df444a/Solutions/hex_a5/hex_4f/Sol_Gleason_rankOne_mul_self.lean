-- Prove2me | solution 1 for Gleason.rankOne_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:41:29.759996+00:00
-- url     : https://prove2.me/submissions/b44890fb-3eac-409b-992e-96440647f06d

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_5d.hex_ec.Thm_Gleason_rankOne_mul_rankOne
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    rankOne v * rankOne v = rankOne v := by
  rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hv]
  simp [rankOne]
end Gleason
