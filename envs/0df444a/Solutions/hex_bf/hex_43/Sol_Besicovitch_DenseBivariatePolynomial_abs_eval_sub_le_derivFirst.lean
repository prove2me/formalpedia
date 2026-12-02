-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivFirst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:14.289186+00:00
-- url     : https://prove2.me/submissions/0591e407-c344-4fec-bacc-63d76403b62d

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm
public import Theorems.hex_24.hex_bd.Thm_Besicovitch_DenseBivariatePolynomial_hasDerivAt_eval_first
public import Theorems.hex_43.hex_cb.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_le_coefficientL1Norm

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) {x₁ x₂ y : ℝ}
    (hx₁ : |x₁| ≤ 1) (hx₂ : |x₂| ≤ 1) (hy : |y| ≤ 1) :
    |eval p x₂ y - eval p x₁ y| ≤
      (coefficientL1Norm (derivFirst p) : ℝ) * |x₂ - x₁| := by
  letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ eval p u y) (f' := fun u ↦ eval (derivFirst p) u y)
    (fun u _ ↦ (hasDerivAt_eval_first p u y).hasDerivWithinAt)
    (fun u hu ↦ abs_eval_le_coefficientL1Norm (derivFirst p)
      (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) hy) (abs_le.mp hx₁) (abs_le.mp hx₂)
  simpa only [Real.norm_eq_abs] using h
end Besicovitch.DenseBivariatePolynomial
