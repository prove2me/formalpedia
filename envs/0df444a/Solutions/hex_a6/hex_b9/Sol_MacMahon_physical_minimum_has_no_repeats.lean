-- Prove2me | solution 1 for MacMahon.physical_minimum_has_no_repeats
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:51.049196+00:00
-- url     : https://prove2.me/submissions/e4477faa-6584-4ac6-bfc5-df3494b8ec7a

module
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Definitions.hex_e9.hex_7b.Def_MacMahon_Submission
public import Theorems.hex_00.hex_e2.Thm_MacMahon_minimum_has_no_repeats
public import Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (ht : total a = 12) (h : PhysicalUniversal a) : ∀ p, a p ≤ 1 :=
  minimum_has_no_repeats a hz ht ((universal_iff_physical a).mpr h)
end MacMahon
