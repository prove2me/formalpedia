-- Prove2me | solution 1 for Erdos274.divisorClosure_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:44.801598+00:00
-- url     : https://prove2.me/submissions/817d10f5-2d91-448c-a0ae-ce8bc47d51eb

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution (R T : Finset ℕ) :
    divisorClosure (R ∪ T) = divisorClosure R ∪ divisorClosure T := by
  ext d
  simp [divisorClosure, or_and_right, exists_or]
end Erdos274
