-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.coefficientL1Norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:54:51.930486+00:00
-- url     : https://prove2.me/submissions/87ec6934-b5cd-4fe3-ad5e-10ffa2f1a6b8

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
theorem _root_.solution (p : DenseUnivariate) : 0 ≤ coefficientL1Norm p := by
  apply List.sum_nonneg
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact abs_nonneg b
end Besicovitch.DenseUnivariate
