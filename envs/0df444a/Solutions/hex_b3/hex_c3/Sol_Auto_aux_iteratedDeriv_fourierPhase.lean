-- Prove2me | solution 1 for Auto.aux_iteratedDeriv_fourierPhase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:46.698479+00:00
-- url     : https://prove2.me/submissions/9619c097-c82b-4700-9563-61cfe6327aba

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5a.hex_e2.Thm_Auto_aux_deriv_fourierPhase

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun t : ℝ => (Real.fourierChar (t * y)).1) =
      fun t => (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ n *
        (Real.fourierChar (t * y)).1 := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [iteratedDeriv_succ, hn]
      funext t
      have hdiff : DifferentiableAt ℝ
          (fun u : ℝ => (Real.fourierChar (u * y)).1) t := by
        have hlin : HasDerivAt (fun u : ℝ => u * y) y t := by
          simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const y
        exact ((Real.hasDerivAt_fourierChar (t * y)).scomp t hlin).differentiableAt
      rw [deriv_const_mul _ hdiff, aux_deriv_fourierPhase]
      ring
end Auto
