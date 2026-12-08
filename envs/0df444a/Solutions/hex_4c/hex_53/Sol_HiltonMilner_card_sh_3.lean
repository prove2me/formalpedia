-- Prove2me | solution 3 for HiltonMilner.card_sh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.031493+00:00
-- url     : https://prove2.me/submissions/ddcca3cf-93c1-4459-a0ee-21d6ea6eeefb

module
public import Mathlib
public import Definitions.hex_48.hex_de.Def_HiltonMilnerLib_Shift
set_option autoImplicit true
@[expose] public section
public section
open Finset
open HiltonMilner
theorem solution (y z : ℕ) (𝒜 : Finset (Finset ℕ)) : #(sh y z 𝒜) = #𝒜 := by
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
