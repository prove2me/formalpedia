-- Prove2me | solution 1 for MacMahon.minimum_size
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:57:41.408659+00:00
-- url     : https://prove2.me/submissions/4da1d65b-b44e-49b6-859d-2bf9ce0dd445

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_e1.hex_16.Thm_MacMahon_physical_minimum
public import Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical
public import Theorems.hex_96.hex_dd.Thm_MacMahon_winner_properties
public import Theorems.hex_b3.hex_57.Thm_MacMahon_winner_universal


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : IsLeast
    {n : ℕ | ∃ a : Inventory, DiagonalZero a ∧ PhysicalUniversal a ∧ total a = n} 12 := by
  constructor
  · exact ⟨winner 0, (winner_properties 0).1,
      (universal_iff_physical _).mp (winner_universal 0), (winner_properties 0).2.1⟩
  · rintro n ⟨a,hz,hu,rfl⟩
    exact physical_minimum a hz hu
end MacMahon
