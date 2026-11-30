-- Prove2me | solution 1 for NUS.exists_departingSystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:13:29.480888+00:00
-- url     : https://prove2.me/submissions/ba898f75-97ce-46a3-b94f-071bee072722

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_c5.hex_62.Thm_NUS_exists_departing_pair
import Theorems.hex_8a.hex_89.Thm_NUS_LiveBlocks_disjoint

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {p n : ℕ} [Fact p.Prime]
    (S : MinimalNUS p n) (P : S.Pairing)
    {V : Type*} [Fintype V] [DecidableEq V] (B : LiveBlocks n V)
    (hlight : ∀ e : OrderedDistinct V,
      2 ^ ((B.block e.1.1).card + (B.block e.1.2).card - 2) < p) :
    Nonempty (DepartingSystem P B) := by
  have hex : ∀ e : OrderedDistinct V,
      ∃ t ∈ MinimalNUS.rectangle (B.block e.1.1) (B.block e.1.2),
        P.μ t ∉ MinimalNUS.rectangle (B.block e.1.1) (B.block e.1.2) := by
    intro e
    apply exists_departing_pair S P
    · exact B.nonempty e.1.1
    · exact B.nonempty e.1.2
    · exact B.disjoint e.2
    · exact hlight e
  choose t ht hout using hex
  exact ⟨⟨t, ht, hout⟩⟩
end NUS
