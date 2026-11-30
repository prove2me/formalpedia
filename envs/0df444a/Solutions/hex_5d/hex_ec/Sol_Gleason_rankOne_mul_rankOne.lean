-- Prove2me | solution 1 for Gleason.rankOne_mul_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:20:32.646468+00:00
-- url     : https://prove2.me/submissions/7679e190-456e-41d9-bb22-e471d3d76687

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (v w : EuclideanSpace ℂ (Fin N)) :
    rankOne v * rankOne w = ⟪v, w⟫_ℂ • vecMulVec (⇑v) (star ⇑w) := by
  rw [rankOne, rankOne, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
end Gleason
