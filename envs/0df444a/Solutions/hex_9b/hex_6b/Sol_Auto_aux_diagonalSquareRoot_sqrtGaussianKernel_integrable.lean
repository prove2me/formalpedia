-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_sqrtGaussianKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:12.131201+00:00
-- url     : https://prove2.me/submissions/d1adb545-b6e7-4dc3-959e-f7bea8f267c9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_79.hex_65.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussianKernel_real
public import Theorems.hex_f1.hex_13.Thm_Auto_aux_norm_le_wienerEnvelope
public import Theorems.hex_4a.hex_ab.Thm_Auto_aux_sqrtGaussianDecayKernel_memW0
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Integrable aux_sqrtGaussianKernel := by
  have hmem := aux_sqrtGaussianDecayKernel_memW0
  have hreal : Integrable aux_sqrtGaussianDecayKernel := by
    refine hmem.2.mono hmem.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Auto.aux_wienerEnvelope_nonneg hmem.1 zero_le_one x)] using
      Auto.aux_norm_le_wienerEnvelope hmem.1 zero_le_one x
  apply hreal.ofReal.congr
  filter_upwards [] with x
  exact (aux_diagonalSquareRoot_sqrtGaussianKernel_real x).symm
end Auto
