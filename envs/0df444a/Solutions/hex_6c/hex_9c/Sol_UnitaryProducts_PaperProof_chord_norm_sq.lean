-- Prove2me | solution 1 for UnitaryProducts.PaperProof.chord_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:05.298161+00:00
-- url     : https://prove2.me/submissions/bd0ba2ca-54ff-4e58-8b99-95d769505264

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_b7.hex_f7.Thm_UnitaryProducts_PaperProof_chord_factorization
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (φ u : ℝ) :
    ‖1 + u • (Complex.exp (-Complex.I * (φ : ℂ)) - 1)‖ ^ 2 =
      1 - (1 - (2 * u - 1) ^ 2) * Real.sin (φ / 2) ^ 2 := by
  rw [Complex.real_smul, chord_factorization, norm_mul]
  have he : -Complex.I * ((φ / 2 : ℝ) : ℂ) = ((-φ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
    mul_zero, zero_mul, sub_zero, zero_sub, one_mul, zero_add]
  linear_combination Real.cos_sq_add_sin_sq (φ / 2)
end UnitaryProducts.PaperProof
