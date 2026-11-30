-- Prove2me | solution 1 for Gleason.ProjectionPackage.equator_combination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:58:42.51924+00:00
-- url     : https://prove2.me/submissions/cc3e9872-ca06-41e5-83e3-82cf9fc070a7

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (x y : EuclideanSpace ℂ (Fin N)) {z : ℂ} (hz : ‖z‖ = 1) :
    ((z.re : ℝ) : ℂ) • (invSqrtTwo • (x + y))
        + ((z.im : ℝ) : ℂ) • (invSqrtTwo • (Complex.I • (x - y)))
      = z • (invSqrtTwo • (x + (conj z ^ 2) • y)) := by
  have hzz : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      invSqrtTwo_re, invSqrtTwo_im, Complex.conj_re, Complex.conj_im, sq]
    linear_combination (-(Real.sqrt 2)⁻¹ * (z.re * (y i).re + z.im * (y i).im)) * hzz
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      invSqrtTwo_re, invSqrtTwo_im, Complex.conj_re, Complex.conj_im, sq]
    linear_combination (-(Real.sqrt 2)⁻¹ * (z.re * (y i).im - z.im * (y i).re)) * hzz
end Gleason.ProjectionPackage
