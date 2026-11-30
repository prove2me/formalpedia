-- Prove2me | solution 1 for Gleason.descent_step_ray
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:17:33.972705+00:00
-- url     : https://prove2.me/submissions/d83d78e1-3bb0-41e9-a057-4b949eb5251e

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution (ζ : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I) * conj ((ρ : ℂ) * ζ)).re
        = ‖(ρ : ℂ) * ζ‖ ^ 2 ∧
      (ζ * conj ((ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I))).re
        = ‖(ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I)‖ ^ 2 := by
  have hμ : Real.sqrt (1 / ρ - 1) ^ 2 = 1 / ρ - 1 := Real.sq_sqrt (by
    rw [sub_nonneg, one_div, one_le_inv₀ hρ0]; exact hρ1)
  have hμρ : ρ * Real.sqrt (1 / ρ - 1) ^ 2 = 1 - ρ := by
    rw [hμ]; field_simp
  constructor
  · simp only [Complex.sq_norm, Complex.normSq_apply, map_mul, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.sq_norm, Complex.normSq_apply, map_mul, map_add, map_one,
      Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im]
    linear_combination (-(ρ * (ζ.re ^ 2 + ζ.im ^ 2))) * hμρ
end Gleason
