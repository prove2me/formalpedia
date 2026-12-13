-- Prove2me | solution 2 for Auto.psiScaled_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:26.83452+00:00
-- url     : https://prove2.me/submissions/b885c075-0095-4da9-93de-be2f92ab655e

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
theorem solution (s : ℕ) (x : ℝ) : psiScaled s x = psiScaledFun s x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold psiScaled; try unfold psiScaledFun; first | rfl | simp_all | ring | omega | grind | aesop)
