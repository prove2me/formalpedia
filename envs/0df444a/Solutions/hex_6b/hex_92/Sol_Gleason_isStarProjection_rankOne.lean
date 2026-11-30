-- Prove2me | solution 1 for Gleason.isStarProjection_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:57:10.010458+00:00
-- url     : https://prove2.me/submissions/cc08bf33-dc90-45f8-b528-33066c448376

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_06.hex_25.Thm_Gleason_rankOne_isHermitian
public import Theorems.hex_a5.hex_4f.Thm_Gleason_rankOne_mul_self

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    IsStarProjection (rankOne v) where
  isIdempotentElem := rankOne_mul_self hv
  isSelfAdjoint := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    exact (rankOne_isHermitian v).eq
end Gleason
