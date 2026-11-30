-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_oneSubGaussian_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:02:33.965978+00:00
-- url     : https://prove2.me/submissions/c384a0be-2483-4cdf-9e5f-d5994f1d929a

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
theorem _root_.solution {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    0 < 1 - Auto.gaussian (t * x) := by
  apply sub_pos.mpr
  change Real.exp (-Real.pi * (t * x) ^ 2) < 1
  rw [← Real.exp_zero, Real.exp_lt_exp]
  have htx : t * x ≠ 0 := mul_ne_zero (ne_of_gt ht) hx
  nlinarith [Real.pi_pos, sq_pos_of_ne_zero htx]
end Auto
