-- Prove2me | solution 1 for Auto.aux_integralFct_fourier_zero_outside_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:58:58.144559+00:00
-- url     : https://prove2.me/submissions/3d161af1-d60d-46d7-8bea-5109cef83eda

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_06.hex_46.Thm_Auto_aux_integralFct_scale_band_mem

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) (t : ℝ) (ht : t ∈ Set.Icc 1 2) (x : ℝ)
    (hx : x ∉ aux_integralFctBand ell) :
    FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))
      (((2 : ℝ) ^ ell) * t * x) = 0 := by
  by_contra hne
  apply hx
  have hmem := hpsi (Function.mem_support.mpr hne)
  have hs : 0 < (2 : ℝ) ^ ell := zpow_pos (by norm_num) _
  have hband := aux_integralFct_scale_band_mem ((2 : ℝ) ^ ell) t x hs ht hmem
  unfold aux_integralFctBand
  have hpow0 : (2 : ℝ) ^ (-ell) = ((2 : ℝ) ^ ell)⁻¹ := by rw [zpow_neg]
  have hpow3 : (2 : ℝ) ^ (-3 - ell) = (1 / 8 : ℝ) * ((2 : ℝ) ^ ell)⁻¹ := by
    rw [show (-3 - ell : ℤ) = (-3 : ℤ) + (-ell) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
    norm_num
  rw [hpow0, hpow3]
  convert hband using 1; ring_nf
end Auto
