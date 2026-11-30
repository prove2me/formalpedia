-- Prove2me | solution 1 for Auto.psiPer_dilate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:52:13.456839+00:00
-- url     : https://prove2.me/submissions/0eec8375-7723-4cfb-8e02-52e7dfcf06bb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_00.hex_1e.Thm_Auto_fourierInv_dilate

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) (w : ℝ) :
    psiPer s w = ((2:ℝ) ^ s) • psiPer 0 ((2:ℝ) ^ s * w) := by
  have hpow : (0:ℝ) < (2:ℝ) ^ s := by positivity
  have hfun : (fun x : ℝ ↦ psiScaledFun 0 (((2:ℝ) ^ s)⁻¹ * x)) = psiScaledFun s := by
    funext x
    rw [psiScaledFun, psiScaledFun, pow_zero, one_mul, inv_pow]
  have hcoe : ∀ t : ℕ, (⇑(psiPer t) : ℝ → ℂ) = 𝓕⁻ (psiScaledFun t) := by
    intro t
    rw [psiPer, SchwartzMap.fourierInv_coe]
    rfl
  have h := fourierInv_dilate (psiScaledFun 0) hpow w
  rw [hfun] at h
  rw [hcoe s, hcoe 0, h]
end Auto
