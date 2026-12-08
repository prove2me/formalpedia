-- Prove2me | solution 2 for Egrs75.digit_le_half_iff_two_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:57:15.306308+00:00
-- url     : https://prove2.me/submissions/19d0ef82-a82e-447a-867e-49282b1e5a5e

module
public import Definitions.hex_5f.hex_bc.Def_LeanPool_Egrs75_CentralBinomialDigits
public import Mathlib.Data.Finset.Attr
public import Definitions.hex_74.hex_75.Def_LeanPool_Egrs75_Defs
set_option autoImplicit true
@[expose] public section
public section
open Egrs75
open Nat
theorem solution {p d : ℕ} (hp2 : 2 ≤ p) (hpodd : Odd p) :
    d ≤ (p - 1) / 2 ↔ 2 * d < p := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
