-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:07.75677+00:00
-- url     : https://prove2.me/submissions/73a1ca38-1979-422a-8e6f-73aa53df3f08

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
theorem _root_.solution (x y : ℝ) : eval first x y = x := by
  simp [first, eval, DenseUnivariate.eval]
end Besicovitch.DenseBivariatePolynomial
