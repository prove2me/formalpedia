-- Prove2me | solution 1 for Auto.aux_standardBumpTail_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:51.378127+00:00
-- url     : https://prove2.me/submissions/9c9529f0-86fd-4b5f-b61f-b0da36e63559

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
theorem _root_.solution (n : ℕ) :
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ) - 2) := by
  rw [show (-(n : ℤ) - 2) = -((n : ℤ) + 2) by omega, zpow_neg]
  rw [zpow_add₀ (by norm_num)]
  norm_num
  rw [← inv_pow]
  norm_num
end Auto
