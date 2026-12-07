-- Prove2me | solution 2 for BooleanIsoperimetry.card_filter_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:29.096601+00:00
-- url     : https://prove2.me/submissions/3ead4f80-39f1-41fe-ace6-b74e13653a77

module
public import Definitions.hex_0c.hex_51.Def_LeanPool_BooleanIsoperimetry_Cube
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
theorem solution (n c : ℕ) :
    (Finset.univ.filter (fun w : Cube n => w.card = c)).card = Nat.choose n c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
