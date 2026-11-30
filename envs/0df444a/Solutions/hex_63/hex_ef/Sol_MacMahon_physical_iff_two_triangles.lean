-- Prove2me | solution 1 for MacMahon.physical_iff_two_triangles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:57:39.876232+00:00
-- url     : https://prove2.me/submissions/31c9d87b-c207-48ba-a783-aecf9dc0dbce

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_0e.hex_98.Thm_MacMahon_physical_classification
public import Theorems.hex_d5.hex_71.Thm_MacMahon_winners_iff_two_triangles


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (ht : total a = 12) : PhysicalUniversal a ↔
    ∃ s : Finset Label, s.card = 3 ∧ a = twoTriangles s := by
  rw [physical_classification a hz ht, winners_iff_two_triangles]
end MacMahon
