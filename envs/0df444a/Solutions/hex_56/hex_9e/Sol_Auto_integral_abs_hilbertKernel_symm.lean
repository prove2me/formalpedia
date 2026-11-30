-- Prove2me | solution 1 for Auto.integral_abs_hilbertKernel_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:05:43.373845+00:00
-- url     : https://prove2.me/submissions/b05e8cce-f32f-4953-8daa-9e5a2e796a4b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_7f.hex_79.Thm_Auto_hilbertKernel_one_sub

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) :
    (∫ θ in (1/2 : ℝ)..1, |hilbertKernel N θ|) = ∫ θ in (0:ℝ)..(1/2 : ℝ),
      |hilbertKernel N θ| := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := (1/2 : ℝ)) (fun θ ↦ |hilbertKernel N θ|) 1
  norm_num at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hilbertKernel_one_sub, abs_neg]
end Auto
