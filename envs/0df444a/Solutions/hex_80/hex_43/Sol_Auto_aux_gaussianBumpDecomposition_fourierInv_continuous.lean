-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_fourierInv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:03:16.317654+00:00
-- url     : https://prove2.me/submissions/0d781d13-5cf2-4032-bda4-dc6adc718309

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
theorem _root_.solution (f : ℝ → ℂ) (hf : Integrable f) :
    Continuous (FourierTransformInv.fourierInv f) := by
  change Continuous (VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) f)
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · fun_prop
  · exact hf
end Auto
