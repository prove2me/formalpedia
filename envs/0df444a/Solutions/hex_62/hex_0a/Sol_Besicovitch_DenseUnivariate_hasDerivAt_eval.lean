-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.hasDerivAt_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:57.983156+00:00
-- url     : https://prove2.me/submissions/806648dd-1096-4e25-ba72-59d5c4080766

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_02.hex_b7.Thm_Besicovitch_DenseUnivariate_eval_deriv_cons

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (p : DenseUnivariate) (x : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (eval p) (eval (deriv p) x) x := by
  letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
  letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
  induction p with
  | nil => simpa [eval, deriv] using hasDerivAt_const x (0 : ℝ)
  | cons a p hp =>
      convert (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul hp) using 1
      · ext z
        simp [eval]
      · simp [eval_deriv_cons]
end Besicovitch.DenseUnivariate
