-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_conj_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:11:13.966852+00:00
-- url     : https://prove2.me/submissions/a68d4a02-568a-4df9-ba97-4e2df2a5cf31

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_0d.hex_56.Thm_Gleason_IsQuadraticLike_polar_symm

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
theorem _root_.solution (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q v u = (starRingEnd ℂ) (sesq q u v) := by
  have h1 : q (v + Complex.I • u) = q (u - Complex.I • v) := by
    have hI : Complex.I • (u - Complex.I • v) = v + Complex.I • u := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, add_comm]
    rw [← hI, hq.smul]
    simp
  have h2 : q (v - Complex.I • u) = q (u + Complex.I • v) := by
    have hI : (-Complex.I) • (u + Complex.I • v) = v - Complex.I • u := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
        add_comm, ← sub_eq_add_neg]
    rw [← hI, hq.smul]
    simp
  have hpol : polar q v (Complex.I • u) = - polar q u (Complex.I • v) := by
    simp only [polar, h1, h2]
    ring
  simp only [sesq, hq.polar_symm v u, hpol]
  simp only [map_sub, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring
end Gleason.IsQuadraticLike
