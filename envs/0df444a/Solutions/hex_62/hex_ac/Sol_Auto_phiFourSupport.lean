-- Prove2me | solution 1 for Auto.phiFourSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:10.503324+00:00
-- url     : https://prove2.me/submissions/7d4c5fc9-9187-4f9a-bffd-02c5d84082ec

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_88.hex_62.Thm_Auto_aux_thetaPrimitive_theta_integrable
public import Theorems.hex_8b.hex_f0.Thm_Auto_thetaPrimitive
public import Theorems.hex_0b.hex_05.Thm_Auto_aux_phiFour_real_scaled_translated_support
public import Theorems.hex_f3.hex_a5.Thm_Auto_aux_phiFour_sum_scaled_translated_support
public import Theorems.hex_36.hex_eb.Thm_Auto_aux_phiFour_TthetaTilde_integrable
public import Theorems.hex_fc.hex_90.Thm_Auto_aux_phiFour_T_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiFour b k x : ℂ))) ⊆
        aux_frequencyAnnulus ∧
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.phiFour b k) x : ℂ))) ⊆
        aux_frequencyAnnulus := by
  have hprim := thetaPrimitive b 2 (by omega) (by norm_num [N_uniPair])
  constructor
  · unfold windowBasedBumpFunctions.phiFour
    exact aux_phiFour_real_scaled_translated_support
      ((2 : ℝ) ^ k) ((2 : ℝ) ^ (-k))
      (windowBasedBumpFunctions.thetaTilde b) aux_frequencyAnnulus hprim.1.1
  · rw [aux_phiFour_T_eq]
    have htheta : Function.support (FourierTransform.fourier
        (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ))) ⊆
        aux_frequencyAnnulus := (bumpBasic b).1
    have hsum := aux_phiFour_sum_scaled_translated_support
      ((2 : ℝ) ^ k) ((2 : ℝ) ^ k * (2 : ℝ) ^ (-k))
      ((2 : ℝ) ^ (-k))
      (aux_sd_T (windowBasedBumpFunctions.thetaTilde b))
      (windowBasedBumpFunctions.theta b)
      aux_frequencyAnnulus
      (aux_phiFour_TthetaTilde_integrable b)
      (aux_thetaPrimitive_theta_integrable b)
      hprim.2.1.1 htheta
    have hform :
        (fun x : ℝ => ((2 : ℝ) ^ k *
          (aux_sd_T (windowBasedBumpFunctions.thetaTilde b)
            (x - (2 : ℝ) ^ (-k)) +
            (2 : ℝ) ^ (-k) * windowBasedBumpFunctions.theta b
              (x - (2 : ℝ) ^ (-k))) : ℝ)) =
        fun x : ℝ => (2 : ℝ) ^ k *
          aux_sd_T (windowBasedBumpFunctions.thetaTilde b)
            (x - (2 : ℝ) ^ (-k)) +
          ((2 : ℝ) ^ k * (2 : ℝ) ^ (-k)) *
            windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k)) := by
      funext x
      ring
    rw [hform]
    exact hsum
end Auto
