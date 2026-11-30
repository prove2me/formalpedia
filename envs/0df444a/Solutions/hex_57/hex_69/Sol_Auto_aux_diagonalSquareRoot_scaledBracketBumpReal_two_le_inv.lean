-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:51.844967+00:00
-- url     : https://prove2.me/submissions/f05e8113-080d-4af4-aa3c-cb895a8aa3f2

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
theorem _root_.solution (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal 2 s x ≤ s⁻¹ := by
  unfold scaledBracketBumpReal
  have hbase : 1 ≤ 1 + |s⁻¹ * x| := by linarith [abs_nonneg (s⁻¹ * x)]
  have hpow : (1 + |s⁻¹ * x|) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  simpa using mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hs.le)
end Auto
