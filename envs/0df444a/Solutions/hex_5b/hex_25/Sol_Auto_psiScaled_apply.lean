-- Prove2me | solution 1 for Auto.psiScaled_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:01:49.519753+00:00
-- url     : https://prove2.me/submissions/8790fac8-ca12-4e59-abd3-7ee3665719af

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
theorem _root_.solution (s : ℕ) (x : ℝ) : psiScaled s x = psiScaledFun s x := rfl
end Auto
