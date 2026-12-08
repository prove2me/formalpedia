-- Prove2me | solution 3 for BooleanIsoperimetry.card_filter_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:13.43341+00:00
-- url     : https://prove2.me/submissions/c38e0c32-1658-497e-b04c-fa816e2b12bc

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
  | (try unfold Cube; try unfold w.card; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
