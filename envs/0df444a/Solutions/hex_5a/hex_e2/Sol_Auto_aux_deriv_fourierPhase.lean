-- Prove2me | solution 1 for Auto.aux_deriv_fourierPhase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:00.740943+00:00
-- url     : https://prove2.me/submissions/a804e3f5-8d2c-46c1-b3cd-0e6333fabee9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi y : ℝ) :
    deriv (fun t : ℝ => (Real.fourierChar (t * y)).1) xi =
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) *
        (Real.fourierChar (xi * y)).1 := by
  have hlin : HasDerivAt (fun t : ℝ => t * y) y xi := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id xi).mul_const y
  have h := (Real.hasDerivAt_fourierChar (xi * y)).scomp xi hlin
  have heq : (y : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I * (Real.fourierChar (xi * y)).1) =
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) *
        (Real.fourierChar (xi * y)).1 := by
    ring
  rw [← heq]
  simpa [Function.comp_def, Complex.real_smul] using h.deriv
end Auto
