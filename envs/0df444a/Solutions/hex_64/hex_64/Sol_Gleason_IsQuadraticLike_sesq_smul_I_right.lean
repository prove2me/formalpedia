-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_smul_I_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:37:45.474929+00:00
-- url     : https://prove2.me/submissions/44de5a87-44f4-4143-a207-ad70fa003b2a

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_e4.hex_52.Thm_Gleason_IsQuadraticLike_polar_neg_right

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
theorem _root_.solution (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u (Complex.I • v) = Complex.I * sesq q u v := by
  have hII : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  simp only [sesq, hII, polar_neg_right]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
end Gleason.IsQuadraticLike
