-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_gaussian_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:05:48.813131+00:00
-- url     : https://prove2.me/submissions/24d85393-1cc3-41c9-9426-4f51adec0f92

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
theorem _root_.solution {a b x : ℝ} (h : 0 ≤ b ^ 2 - a ^ 2) :
    Auto.gaussian (b * x) =
      Auto.gaussian (a * x) *
        Auto.gaussian (Real.sqrt (b ^ 2 - a ^ 2) * x) := by
  change Real.exp (-Real.pi * (b * x) ^ 2) =
    Real.exp (-Real.pi * (a * x) ^ 2) *
      Real.exp (-Real.pi * (Real.sqrt (b ^ 2 - a ^ 2) * x) ^ 2)
  rw [← Real.exp_add]
  congr 1
  simp only [mul_pow]
  rw [Real.sq_sqrt h]
  ring
end Auto
