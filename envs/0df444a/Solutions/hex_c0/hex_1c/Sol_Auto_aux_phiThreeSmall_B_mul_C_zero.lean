-- Prove2me | solution 1 for Auto.aux_phiThreeSmall.B_mul_C_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:57:22.018781+00:00
-- url     : https://prove2.me/submissions/95ad3e11-fb6a-4bae-8020-5cb37aa129a1

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_08.hex_97.Thm_Auto_aux_phiThreeSmall_C_support
public import Theorems.hex_fc.hex_16.Thm_Auto_aux_phiThreeSmall_annulus_abs_lower
public import Theorems.hex_e8.hex_79.Thm_Auto_aux_phiThreeSmall_scaled_outside

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeSmall
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) (hk : k < -2) :
    B b k * C b = 0 := by
  funext x
  by_cases hc : C b x = 0
  · simp [hc]
  · have hcmem : x ∈ Function.support (C b) := Function.mem_support.mpr hc
    have hann : x ∈ aux_frequencyAnnulus := C_support b hcmem
    have habs : 1 / 4 ≤ |x| := annulus_abs_lower hann
    have hout : (2 : ℝ) ^ (-k) * x ∉ Set.Icc (-1 : ℝ) 1 :=
      scaled_outside k hk x habs
    have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
    have hB : B b k x = 0 := by
      apply Function.notMem_support.mp
      intro hsupp
      exact hout (hwin.2.2.1 hsupp)
    simp [hB]
end Auto.aux_phiThreeSmall
