-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:16.432307+00:00
-- url     : https://prove2.me/submissions/e2157e5e-1aa2-4018-8d81-b6c6e6f3b3d7

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p q : DenseBivariatePolynomial) (x y : ℝ) :
    eval (add p q) x y = eval p x y + eval q x y := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p hp =>
      cases q with
      | nil => simp [add, eval]
      | cons b q => simp [add, eval, DenseUnivariate.eval_add, hp]; ring
end Besicovitch.DenseBivariatePolynomial
