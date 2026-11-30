-- Prove2me | solution 1 for Gleason.IsQuadraticLike.sesq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:34:51.799918+00:00
-- url     : https://prove2.me/submissions/62b6be79-7e56-4240-bb37-9ad83787eb6c

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_a0.hex_93.Thm_Gleason_IsQuadraticLike_zero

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
theorem _root_.solution (v : EuclideanSpace ℂ (Fin N)) : sesq q v v = ((q v : ℝ) : ℂ) := by
  have hdiag : polar q v v = 4 * q v := by
    have h2 : v + v = ((2 : ℝ) : ℂ) • v := by push_cast; rw [two_smul]
    have hn2 : ‖((2 : ℝ) : ℂ)‖ ^ 2 = 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [polar, h2, hq.smul, hn2, sub_self, hq.zero, sub_zero]
  have hIv : polar q v (Complex.I • v) = 0 := by
    have hneg : (-Complex.I) • (v + Complex.I • v) = v - Complex.I • v := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
        add_comm, ← sub_eq_add_neg]
    rw [polar, ← hneg, hq.smul]
    simp
  rw [sesq, hdiag, hIv]
  push_cast
  ring
end Gleason.IsQuadraticLike
