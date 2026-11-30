-- Prove2me | solution 1 for Auto.aux_rho_standard_fourScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:05.691934+00:00
-- url     : https://prove2.me/submissions/37718096-6acb-4324-8c63-8b912e0325e3

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
public import Theorems.hex_75.hex_a2.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_one
public import Theorems.hex_42.hex_dc.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_two
public import Theorems.hex_0d.hex_28.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_zero
public import Theorems.hex_fd.hex_fd.Thm_Auto_fourScaleGaussianKernel
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x : ℝ, ‖fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 *
          (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) := by
  refine fourScaleGaussianKernel ((2 : ℝ) ^ 18) 2 (by norm_num)
    (fun x : ℝ => (standardBump x : ℂ))
    (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
    aux_standardBumpComplex_memW0 rfl (by positivity)
    (closure_minimal (standardBumpProperties_fourierShape).2.1 isClosed_Icc)
    (standardBumpProperties_fourierShape).2.2
    (aux_standardBumpComplex_fourier_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    (by
      intro m hm xi
      interval_cases m
      · exact (aux_standardBump_fourier_iteratedDeriv_le_zero xi).trans (by norm_num)
      · exact (aux_standardBump_fourier_iteratedDeriv_le_one xi).trans (by norm_num)
      · exact aux_standardBump_fourier_iteratedDeriv_le_two xi)
    muMinus muPlus lambdaMinus lambdaPlus nu
    hmuMinus hmuPlus hlambdaMinus hlambdaPlus hscales hnu
end Auto
