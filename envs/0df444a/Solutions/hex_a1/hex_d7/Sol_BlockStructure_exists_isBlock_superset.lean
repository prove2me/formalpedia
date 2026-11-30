-- Prove2me | solution 1 for BlockStructure.exists_isBlock_superset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:56.1416+00:00
-- url     : https://prove2.me/submissions/6299f3c0-6eee-4281-add5-9043210d1a3c

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6c.hex_d8.Thm_GraphBlocks_exists_isBlock_superset


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
namespace BlockStructure
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B :=
  GraphBlocks.exists_isBlock_superset G hS
end BlockStructure
