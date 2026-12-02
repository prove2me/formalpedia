-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.eval_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:54:48.462353+00:00
-- url     : https://prove2.me/submissions/775d58ee-3d03-498b-90f6-82850df79a01

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (a : ℚ) (p : DenseUnivariate) (x : ℝ) :
    eval (scale a p) x = a * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons b p hp =>
      simp only [scale] at hp
      simp [scale, eval, hp]
      ring
end Besicovitch.DenseUnivariate
