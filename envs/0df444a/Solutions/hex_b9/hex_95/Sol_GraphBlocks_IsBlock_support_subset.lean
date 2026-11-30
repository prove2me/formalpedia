-- Prove2me | solution 1 for GraphBlocks.IsBlock.support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:11:45.751802+00:00
-- url     : https://prove2.me/submissions/0cfd3200-c7b8-4a64-91c8-5929e876f2cf

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_b2.hex_b6.Thm_GraphBlocks_IsNonseparable_union_path

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsBlock
theorem _root_.solution [Finite V] {B : Set V} (hB : IsBlock G B) {a b : V} (ha : a ∈ B)
    (hb : b ∈ B) (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ B := by
  have := hB.2 _ Set.subset_union_left (hB.1.union_path ha hb hab p hp)
  intro z hz
  rw [← this]
  exact Or.inr hz
end IsBlock
end GraphBlocks
