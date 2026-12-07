-- Prove2me | solution 2 for BooleanIsoperimetry.upperShadow_eq_upperShadowVal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:54.394966+00:00
-- url     : https://prove2.me/submissions/bec5f3c1-c2ff-4226-8974-6c997023b019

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
