-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.eval_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:15.690857+00:00
-- url     : https://prove2.me/submissions/2c438c9d-11c4-4c15-a751-fe3eb654559c

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (p q : DenseUnivariate) (x : ℝ) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p hp => simp [mul, eval, eval_add, eval_scale, hp]; ring
end Besicovitch.DenseUnivariate
