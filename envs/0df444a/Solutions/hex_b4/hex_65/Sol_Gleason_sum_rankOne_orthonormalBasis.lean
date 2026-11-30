-- Prove2me | solution 1 for Gleason.sum_rankOne_orthonormalBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:10.958391+00:00
-- url     : https://prove2.me/submissions/93d5cac4-da7f-439e-97cf-380d74c3ee78

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_b1.hex_f6.Thm_Gleason_colMatrix_mul_conjTranspose_of_orthonormalBasis
public import Theorems.hex_40.hex_06.Thm_Gleason_sum_rankOne_eq

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, rankOne (b i) = 1 := by
  rw [sum_rankOne_eq, colMatrix_mul_conjTranspose_of_orthonormalBasis]
end Gleason
