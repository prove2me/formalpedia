-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_second
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:09.551157+00:00
-- url     : https://prove2.me/submissions/36d1dbbe-99f8-4816-9658-825d4436b399

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (x y : ℝ) : eval second x y = y := by
  simp [second, eval, DenseUnivariate.eval]
end Besicovitch.DenseBivariatePolynomial
