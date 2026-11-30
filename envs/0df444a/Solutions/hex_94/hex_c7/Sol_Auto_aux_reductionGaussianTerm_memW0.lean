-- Prove2me | solution 1 for Auto.aux_reductionGaussianTerm_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:20.805188+00:00
-- url     : https://prove2.me/submissions/124f9eaa-296e-46a3-9e36-3e2a4f287124

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_cd.hex_ef.Thm_Auto_aux_reduction_CincreaseDataGaussianExpansion_nonneg
public import Theorems.hex_ea.hex_32.Thm_Auto_aux_reductionGaussianSum_memW0
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) : MemW0 (aux_reductionGaussianTerm D h w N j) := by
  have hscalar : 0 ≤ C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
      gaussianExpansionWeight (aux_reductionFinTwoNatEnum N) := by
    exact mul_nonneg
      (mul_nonneg aux_reduction_CincreaseDataGaussianExpansion_nonneg
        (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _)
  convert aux_memW0_const_mul_nonneg
    (aux_reductionGaussianSum_memW0 D h w (aux_reductionFinTwoNatEnum N) j) _ hscalar using 1
  funext x
  unfold aux_reductionGaussianTerm
  ring
end Auto
