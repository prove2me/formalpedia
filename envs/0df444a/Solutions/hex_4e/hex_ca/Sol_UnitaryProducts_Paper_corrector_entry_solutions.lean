-- Prove2me | solution 1 for UnitaryProducts.Paper.corrector_entry_solutions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:02.477749+00:00
-- url     : https://prove2.me/submissions/e98d2a69-91fe-4b27-a372-373db166cd45

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hx : x ≠ 0) (a : ℂ) :
    let Y : ℂ → ℝ → ℂ := fun c τ ↦
      (1 / (x : ℂ) ^ 2 - I * (τ : ℂ) / x) * a + c * Complex.exp (-(I * (τ : ℂ) * x))
    (∀ (c : ℂ) (τ : ℝ), HasDerivAt (Y c) ((τ : ℂ) * a - I * x * Y c τ) τ) ∧
    (∀ y : ℝ → ℂ, (∀ τ : ℝ, HasDerivAt y ((τ : ℂ) * a - I * x * y τ) τ) → ∃ c, y = Y c) ∧
    (∀ c : ℂ, Y c (1 / 2) - Y c (-1 / 2) = -I * (a / x + 2 * c * Real.sin (x / 2))) ∧
    (Real.sin (x / 2) ≠ 0 →
      Y (-a / (2 * x * Real.sin (x / 2))) (1 / 2) =
          UnitaryProducts.Corrector.frameMult x * a ∧
        Y (-a / (2 * x * Real.sin (x / 2))) (-1 / 2) =
          UnitaryProducts.Corrector.frameMult x * a) := by
  intro Y
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hinv : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hxC
  have hY : ∀ (c : ℂ) (τ : ℝ), HasDerivAt (Y c) ((τ : ℂ) * a - I * x * Y c τ) τ := by
    intro c τ
    have ht := hasDerivAt_ofReal τ
    have h := ((((ht.const_mul I).div_const (x : ℂ)).const_sub (1 / (x : ℂ) ^ 2)).mul_const
      a).add ((((ht.const_mul I).mul_const (x : ℂ)).neg.cexp).const_mul c)
    dsimp only [Y]
    refine h.congr_deriv ?_
    symm
    linear_combination ((τ : ℂ) * a * I ^ 2 - I * (x : ℂ)⁻¹ * a) * hinv + (τ : ℂ) * a * I_sq
  have huniq : ∀ y : ℝ → ℂ, (∀ τ : ℝ, HasDerivAt y ((τ : ℂ) * a - I * x * y τ) τ) →
      ∃ c, y = Y c := by
    intro y hy
    have hg : ∀ τ : ℝ, HasDerivAt
        (fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * x) * (y t - Y 0 t)) 0 τ := by
      intro τ
      refine (((((hasDerivAt_ofReal τ).const_mul I).mul_const (x : ℂ)).cexp).mul
        ((hy τ).sub (hY 0 τ))).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    refine ⟨y 0 - Y 0 0, funext fun τ ↦ ?_⟩
    have he := congrArg (fun z ↦ Complex.exp (-(I * (τ : ℂ) * x)) * z)
      (is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) τ 0)
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.exp_neg,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)] at he
    simp only [Y, Complex.exp_neg] at he ⊢
    linear_combination he
  have e1 : Complex.exp (-(I * (1 / 2 : ℂ) * x)) =
      Complex.cos (x / 2) - Complex.sin (x / 2) * I := by
    rw [show -(I * (1 / 2 : ℂ) * x) = -((x : ℂ) / 2) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have e2 : Complex.exp (-(I * (-1 / 2 : ℂ) * x)) =
      Complex.cos (x / 2) + Complex.sin (x / 2) * I := by
    rw [show -(I * (-1 / 2 : ℂ) * x) = (x : ℂ) / 2 * I by ring, Complex.exp_mul_I]
  refine ⟨hY, huniq, fun c ↦ ?_, fun hs ↦ ?_⟩
  · simp only [Y]
    push_cast
    rw [e1, e2]
    ring
  · have hsC : Complex.sin (x / 2) ≠ 0 := by exact_mod_cast hs
    rw [UnitaryProducts.Corrector.frameMult, if_neg hx, Real.cot_eq_cos_div_sin]
    simp only [Y]
    push_cast
    rw [e1, e2]
    constructor <;> field_simp <;> ring
end UnitaryProducts.Paper
