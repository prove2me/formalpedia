-- Prove2me | solution 1 for Auto.aux_standardBump_first_sinc_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:33:39.355617+00:00
-- url     : https://prove2.me/submissions/e2c24218-6042-4adb-80a0-c5929c9106bb

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f5.hex_27.Thm_Auto_aux_abs_sinc_mul_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ 0)| ≤
      4 * (1 + |x|)⁻¹ := by
  have hphase : |Real.sinc ((Real.pi / 4) * x)| ≤ 4 * (1 + |x|)⁻¹ := by
    apply aux_abs_sinc_mul_le_majorant
    · positivity
    · norm_num
    · nlinarith [Real.pi_gt_three]
  simpa using hphase
end Auto
