-- Prove2me | solution 2 for MohP3.HilbertBurch.rowMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:30.231609+00:00
-- url     : https://prove2.me/submissions/4e47e638-3903-4fa7-96bb-4097d94ef2bc

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Mathlib
public import Definitions.hex_0f.hex_db.Def_MohP3_HilbertBurch
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open MohP3 MohP3.HilbertBurch
open Matrix
variable {S : Type*} [CommRing S]
theorem solution (f : Fin 4 → S) (a : Fin 4 → S) : rowMap f a = a ⬝ᵥ f := by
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
  | (try unfold rowMap; first | rfl | simp_all | ring | omega | grind | aesop)
