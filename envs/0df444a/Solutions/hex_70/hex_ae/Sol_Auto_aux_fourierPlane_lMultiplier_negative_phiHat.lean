-- Prove2me | solution 1 for Auto.aux_fourierPlane_lMultiplier_negative_phiHat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:18.342374+00:00
-- url     : https://prove2.me/submissions/3de5ccfa-4284-40b1-a34a-9c74f892946c

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_36.hex_86.Thm_Auto_aux_fourierPlane_lMultiplier_negative
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1
            (j - (geometricDelta γ : ℤ) - 1)) * (ξ.1 + ξ.2)) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1
            (j - (geometricDelta γ : ℤ) - 1)) * (ξ.1 + ξ.2))) := by
  rw [aux_fourierPlane_lMultiplier_negative γ ι i j hzero hnegative ξ,
    aux_fourierReal_standardBumpRescale_sub]
  · exact mul_pos (zpow_pos (by norm_num) _)
      (aux_spacedSequence_pos (γ.scales_spaced i 1) _)
  · exact mul_pos (zpow_pos (by norm_num) _)
      (aux_spacedSequence_pos (γ.scales_spaced i 1) _)
end Auto
