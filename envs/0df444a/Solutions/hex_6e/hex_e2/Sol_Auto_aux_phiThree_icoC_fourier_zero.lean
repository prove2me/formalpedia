-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_fourier_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:39:46.766394+00:00
-- url     : https://prove2.me/submissions/b2ce9ddf-c36c-47a3-aa9c-8e3812439a52

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution : FourierTransform.fourier icoC 0 = 1 := by
  rw [Real.fourier_real_eq]
  have hphasezero : (𝐞 (0 : ℝ) : Circle) = 1 := by
    apply Subtype.ext
    rw [Real.fourierChar_apply]
    simp
  simp only [mul_zero, neg_zero, hphasezero, one_smul]
  rw [show icoC = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ => (1 : ℂ)) by
    funext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;>
      simp [icoC, aux_indicator, hx],
    MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  norm_num [Real.volume_Ico]
end Auto.aux_phiThree
