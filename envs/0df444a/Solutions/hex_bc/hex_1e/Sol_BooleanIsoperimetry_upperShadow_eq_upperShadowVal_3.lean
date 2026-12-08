-- Prove2me | solution 3 for BooleanIsoperimetry.upperShadow_eq_upperShadowVal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:07.528422+00:00
-- url     : https://prove2.me/submissions/a76b2fbd-82b9-4b65-9854-9723b1dd7f25

module
public import Definitions.hex_91.hex_50.Def_LeanPool_BooleanIsoperimetry_Shadow
public import Definitions.hex_cc.hex_3b.Def_LeanPool_BooleanIsoperimetry_KruskalKatona
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Definitions.hex_67.hex_3c.Def_LeanPool_BooleanIsoperimetry_SetFamilyShadow
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open Finset
open BooleanIsoperimetry
theorem solution (N r t : ℕ) :
    upperShadow N r t = upperShadowVal N r t := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold upperShadow; try unfold upperShadowVal; first | rfl | omega | ring | norm_num | simp_all | grind)
