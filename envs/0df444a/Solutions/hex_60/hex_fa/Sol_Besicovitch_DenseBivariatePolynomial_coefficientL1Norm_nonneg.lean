-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.coefficientL1Norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:32.820877+00:00
-- url     : https://prove2.me/submissions/74a3019a-8223-4aab-8ab0-1c93f6d8939c

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_96.hex_d6.Thm_Besicovitch_DenseUnivariate_coefficientL1Norm_nonneg

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) : 0 ≤ coefficientL1Norm p := by
  apply List.sum_nonneg
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact DenseUnivariate.coefficientL1Norm_nonneg b
end Besicovitch.DenseBivariatePolynomial
