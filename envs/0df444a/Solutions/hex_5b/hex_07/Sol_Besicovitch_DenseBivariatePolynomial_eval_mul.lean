-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:04.983073+00:00
-- url     : https://prove2.me/submissions/4e84461a-f54f-4e7b-87b6-b8a4dc03119e

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add
public import Theorems.hex_b0.hex_1f.Thm_Besicovitch_DenseBivariatePolynomial_eval_scaleRow

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p q : DenseBivariatePolynomial) (x y : ℝ) :
    eval (mul p q) x y = eval p x y * eval q x y := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p hp => simp [mul, eval, eval_add, eval_scaleRow, hp, DenseUnivariate.eval]; ring
end Besicovitch.DenseBivariatePolynomial
