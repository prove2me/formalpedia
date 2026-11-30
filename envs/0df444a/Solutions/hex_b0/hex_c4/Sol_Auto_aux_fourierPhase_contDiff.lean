-- Prove2me | solution 1 for Auto.aux_fourierPhase_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:50:33.245855+00:00
-- url     : https://prove2.me/submissions/d9d26145-7a58-41dc-bbba-4a8cfaa8e136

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
theorem _root_.solution (N : ℕ) (y : ℝ) :
    ContDiff ℝ N (fun t : ℝ => (Real.fourierChar (t * y)).1) := by
  have hreal : ContDiff ℝ N (fun t : ℝ => 2 * Real.pi * (t * y)) := by
    fun_prop
  have hcomplex : ContDiff ℝ N
      (fun t : ℝ => ((2 * Real.pi * (t * y) : ℝ) : ℂ)) := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp hreal)
  rw [show (fun t : ℝ => (Real.fourierChar (t * y)).1) =
      fun t => Complex.exp (((2 * Real.pi * (t * y) : ℝ) : ℂ) * Complex.I) by
    funext t
    rw [Real.fourierChar_apply]]
  exact (hcomplex.mul contDiff_const).cexp
end Auto
