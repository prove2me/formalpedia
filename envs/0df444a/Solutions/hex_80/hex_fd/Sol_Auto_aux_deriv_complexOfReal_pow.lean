-- Prove2me | solution 1 for Auto.aux_deriv_complexOfReal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:50.851+00:00
-- url     : https://prove2.me/submissions/468c8bab-d5ee-4324-9b29-c63311122693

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
theorem _root_.solution (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => (t : ℂ) ^ k) x =
      (k : ℂ) * (x : ℂ) ^ (k - 1) := by
  have h := (((hasDerivAt_id (x : ℂ)).pow k).comp_ofReal).deriv
  have hfun : (fun y : ℝ => (id ^ k : ℂ → ℂ) (y : ℂ)) =
      fun y : ℝ => (y : ℂ) ^ k := by
    funext y
    simp
  rw [hfun] at h
  simpa only [id_eq, mul_one] using h
end Auto
