-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_scaleRow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:00.592098+00:00
-- url     : https://prove2.me/submissions/86ed21e0-90c4-4ec3-b04b-1d833dafaa0d

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_96.hex_6e.Thm_Besicovitch_DenseUnivariate_eval_mul

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (a : DenseUnivariate) (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (scaleRow a p) x y = DenseUnivariate.eval a y * eval p x y := by
  induction p with
  | nil => simp [scaleRow, eval]
  | cons b p hp =>
      simp only [scaleRow] at hp
      simp [scaleRow, eval, DenseUnivariate.eval_mul, hp]
      ring
end Besicovitch.DenseBivariatePolynomial
