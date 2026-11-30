-- Prove2me | solution 1 for Gleason.colMatrix_mul_conjTranspose_of_orthonormalBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:30:10.242293+00:00
-- url     : https://prove2.me/submissions/067120f0-cd0c-49da-8070-22ab306a6c1a

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_27.hex_85.Thm_Gleason_conjTranspose_mul_colMatrix_of_orthonormal

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}
namespace Gleason
theorem _root_.solution
    (b : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Fin N))) :
    colMatrix b * (colMatrix b)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_colMatrix_of_orthonormal b.orthonormal)
end Gleason
