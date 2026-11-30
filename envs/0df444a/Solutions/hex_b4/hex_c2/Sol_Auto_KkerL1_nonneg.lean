-- Prove2me | solution 1 for Auto.KkerL1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:22:37.932233+00:00
-- url     : https://prove2.me/submissions/692d6a27-bbbd-47e1-91f0-fb01b896e779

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
theorem _root_.solution (s : ℕ) : 0 ≤ KkerL1 s :=
  intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ norm_nonneg _
end Auto
