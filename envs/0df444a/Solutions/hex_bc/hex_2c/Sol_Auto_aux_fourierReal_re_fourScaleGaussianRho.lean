-- Prove2me | solution 1 for Auto.aux_fourierReal_re_fourScaleGaussianRho
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:10.100125+00:00
-- url     : https://prove2.me/submissions/f6768067-ef82-467b-8d66-e0e29c676ee4

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_76.hex_44.Thm_Auto_aux_fourScaleGaussianRho_memW0
public import Theorems.hex_ec.hex_57.Thm_Auto_aux_fourScaleGaussianRhoFrequency_even
public import Theorems.hex_20.hex_b6.Thm_Auto_aux_fourScaleGaussianRhoFrequency_real
public import Theorems.hex_f9.hex_b5.Thm_Auto_aux_fourierReal_re_fourierInv_of_real_even
public import Theorems.hex_e6.hex_2e.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
public import Theorems.hex_7d.hex_c1.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_continuous
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) (xi : ℝ) :
    aux_fourierReal (fun q =>
      (fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu q).re) xi =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu xi := by
  apply aux_fourierReal_re_fourierInv_of_real_even
  · exact aux_gaussianBumpDecomposition_rhoFrequency_continuous
      _ aux_standardBumpComplex_fourier_contDiff.continuous
      (standardBumpProperties_fourierShape).2.2 hmuMinus hscales
  · apply Continuous.integrable_of_hasCompactSupport
      (aux_gaussianBumpDecomposition_rhoFrequency_continuous
        _ aux_standardBumpComplex_fourier_contDiff.continuous
        (standardBumpProperties_fourierShape).2.2 hmuMinus hscales)
    exact aux_gaussianBumpDecomposition_rhoFrequency_compactSupport _
      hlambdaMinus hlambdaPlus
      (closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc)
      muMinus muPlus nu
  · change Integrable (fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu)
    exact Auto.aux_memW0_integrable_of_addHaar
      (aux_fourScaleGaussianRho_memW0 hmuMinus hmuPlus hlambdaMinus hlambdaPlus hscales hnu)
  · exact aux_fourScaleGaussianRhoFrequency_real
      muMinus muPlus lambdaMinus lambdaPlus nu
  · exact aux_fourScaleGaussianRhoFrequency_even
      muMinus muPlus lambdaMinus lambdaPlus nu
end Auto
