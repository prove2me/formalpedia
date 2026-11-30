-- Prove2me | solution 1 for Auto.aux_fourScaleGaussianRho_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:53:51.574432+00:00
-- url     : https://prove2.me/submissions/adbba34c-da64-4418-9aa8-d4aa24025cd7

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_75.hex_a2.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_one
public import Theorems.hex_42.hex_dc.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_two
public import Theorems.hex_0d.hex_28.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_zero
public import Theorems.hex_fd.hex_fd.Thm_Auto_fourScaleGaussianKernel
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      muMinus muPlus lambdaMinus lambdaPlus nu) := by
  refine (fourScaleGaussianKernel ((2 : ℝ) ^ 18) 2 (by norm_num)
    (fun x : ℝ => (standardBump x : ℂ))
    (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
    aux_standardBumpComplex_memW0 rfl (by positivity)
    ?_ ?_ ?_ ?_ muMinus muPlus lambdaMinus lambdaPlus nu
    hmuMinus hmuPlus hlambdaMinus hlambdaPlus hscales hnu).1
  · exact closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc
  · exact (standardBumpProperties_fourierShape).2.2
  · apply aux_standardBumpComplex_fourier_contDiff.of_le
    exact WithTop.coe_le_coe.mpr le_top
  · intro m hm xi
    interval_cases m
    · exact (aux_standardBump_fourier_iteratedDeriv_le_zero xi).trans (by norm_num)
    · exact (aux_standardBump_fourier_iteratedDeriv_le_one xi).trans (by norm_num)
    · exact aux_standardBump_fourier_iteratedDeriv_le_two xi
end Auto
