-- Prove2me | solution 1 for Auto.Kker_eq_tsum_psiPer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:45:35.227253+00:00
-- url     : https://prove2.me/submissions/e6901cd4-1ac1-4b70-b938-683840b08d97

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) (θ : ℝ) :
    Kker s θ = ∑' n : ℤ, psiPer s (θ + n) := by
  have hP := SchwartzMap.tsum_eq_tsum_fourier (psiPer s) θ
  rw [Kker, hP]
  refine tsum_congr fun n ↦ ?_
  have hF : (𝓕 (psiPer s) : 𝓢(ℝ, ℂ)) = psiScaled s := by
    rw [psiPer, FourierTransform.fourier_fourierInv_eq]
  rw [hF]
  congr 1
  rw [eZ, e, fourier_coe_apply]
  congr 1
  push_cast
  ring
end Auto
