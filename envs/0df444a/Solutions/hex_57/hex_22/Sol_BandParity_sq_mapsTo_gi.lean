-- Prove2me | solution 1 for BandParity.sq_mapsTo_gi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:09:05.730997+00:00
-- url     : https://prove2.me/submissions/68b1c53d-6fbb-4494-9700-bbc223a6bc1c

module
public import Definitions.hex_e0.hex_04.Def_BandParity_Laws
public import Definitions.hex_7e.hex_da.Def_BandParity_Main
public import Theorems.hex_bf.hex_e1.Thm_BandParity_mem_cls
public import Theorems.hex_44.hex_56.Thm_BandParity_gi_im
public import Theorems.hex_ce.hex_92.Thm_BandParity_gi_re
public import Theorems.hex_f2.hex_1c.Thm_BandParity_gi_sq
attribute [local simp] BandParity.gi_im
attribute [local simp] BandParity.gi_re



set_option autoImplicit true
@[expose] public section
public section
open BandParity
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
include hχ
omit hχ
namespace BandParity
theorem _root_.solution : Set.MapsTo (fun x : ZMod p => x ^ 2) (cls χ gi : Set (ZMod p))
    (cls χ (-1) : Set (ZMod p)) := by
  intro u hu; rw [mem_cls] at hu ⊢; simp only [map_pow, hu, gi_sq]
end BandParity
