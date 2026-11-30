-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_gaussian_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:04:55.445648+00:00
-- url     : https://prove2.me/submissions/2899b7f1-3562-434e-bb6e-4c96bc2e6348

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (a s x : ℝ) (hs : 0 ≤ s) :
    Auto.gaussian (a * x) ^ s = Auto.gaussian (a * Real.sqrt s * x) := by
  rw [Real.rpow_def_of_pos (aux_gaussian_pos _)]
  simp only [Auto.gaussian, Auto.gaussian, Real.log_exp]
  congr 1
  simp only [mul_pow]
  rw [Real.sq_sqrt hs]
  ring
end Auto
