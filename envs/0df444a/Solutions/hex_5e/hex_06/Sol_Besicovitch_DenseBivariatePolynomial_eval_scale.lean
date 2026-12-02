-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:03.901642+00:00
-- url     : https://prove2.me/submissions/3764fc42-a3c7-407d-8dfe-28206e07677d

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (a : ℚ) (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (scale a p) x y = a * eval p x y := by
  induction p with
  | nil => simp [scale, eval]
  | cons b p hp =>
      simp only [scale] at hp
      simp [scale, eval, DenseUnivariate.eval_scale, hp]
      ring
end Besicovitch.DenseBivariatePolynomial
