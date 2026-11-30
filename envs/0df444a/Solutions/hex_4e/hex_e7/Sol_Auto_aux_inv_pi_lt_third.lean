-- Prove2me | solution 1 for Auto.aux_inv_pi_lt_third
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:28:12.126236+00:00
-- url     : https://prove2.me/submissions/f2c03fe3-ebcf-4144-8b00-2287f7ecc3de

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
theorem _root_.solution : Real.pi⁻¹ < (1 / 3 : ℝ) := by
  calc
    Real.pi⁻¹ < (3 : ℝ)⁻¹ :=
      (inv_lt_inv₀ Real.pi_pos (by norm_num)).mpr Real.pi_gt_three
    _ = 1 / 3 := by norm_num
end Auto
