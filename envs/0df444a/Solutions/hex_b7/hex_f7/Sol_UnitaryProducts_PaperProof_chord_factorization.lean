-- Prove2me | solution 1 for UnitaryProducts.PaperProof.chord_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:09:16.323346+00:00
-- url     : https://prove2.me/submissions/85e5f5b6-0c2e-4678-bc07-88fa115cc0bf

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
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
    1 + (u : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) - 1) =
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        ((Real.cos (φ / 2) : ℂ) - Complex.I * (2 * u - 1 : ℝ) * Real.sin (φ / 2)) := by
  have hexp (x : ℝ) : Complex.exp (-Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
  rw [hexp φ, hexp (φ / 2)]
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (φ / 2) = φ by ring]
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (φ / 2) = φ by ring]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.one_im,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, sub_zero, zero_sub]
  · rw [hc]
    linear_combination (2 * u - 1) * Real.cos_sq_add_sin_sq (φ / 2)
  · rw [hs]
    ring
end UnitaryProducts.PaperProof
