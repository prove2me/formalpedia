-- Prove2me | solution 1 for Auto.lintegral_enorm_psiPer_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:33.922144+00:00
-- url     : https://prove2.me/submissions/70cd3274-fe18-41f8-8660-ddf60f249cc7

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
theorem _root_.solution : (∫⁻ y, ‖psiPer 0 y‖ₑ) < ⊤ :=
  (SchwartzMap.integrable (psiPer 0)).hasFiniteIntegral
end Auto
