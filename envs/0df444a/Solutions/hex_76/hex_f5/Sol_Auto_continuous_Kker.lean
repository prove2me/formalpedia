-- Prove2me | solution 1 for Auto.continuous_Kker
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:52:18.966701+00:00
-- url     : https://prove2.me/submissions/bf5d1f40-acf8-4cd3-ae87-109bf2c6223f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_0a.hex_38.Thm_Auto_Kker_eq_finsum
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ


set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) : Continuous (Kker s) := by
  have hfun : Kker s = fun θ ↦ ∑ n ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉),
      (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ n θ := funext (Kker_eq_finsum s)
  rw [hfun]
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_eZ n)
end Auto
