-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:10.028491+00:00
-- url     : https://prove2.me/submissions/0ec76ae9-8dd8-4cab-8d07-7fa65f9d6a12

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_96.hex_6e.Thm_Besicovitch_DenseUnivariate_eval_mul
public import Theorems.hex_5b.hex_07.Thm_Besicovitch_DenseBivariatePolynomial_eval_mul
public import Theorems.hex_1f.hex_fd.Thm_Besicovitch_DenseBivariatePolynomial_eval_constant

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) (n : ℕ) (x y : ℝ) :
    eval (pow p n) x y = eval p x y ^ n := by
  induction n with
  | zero => simp [pow, eval_constant]
  | succ n hn => simp [pow, eval_mul, hn, pow_succ]
end Besicovitch.DenseBivariatePolynomial
