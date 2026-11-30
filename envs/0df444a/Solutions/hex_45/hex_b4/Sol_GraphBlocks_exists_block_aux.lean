-- Prove2me | solution 1 for GraphBlocks.exists_block_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:49.018043+00:00
-- url     : https://prove2.me/submissions/09084b4d-77e3-48ff-aeab-963ab19ff45b

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) :
    ∃ B : Set V, IsBlock G B ∧ S ⊆ B := by
  obtain ⟨B, hB⟩ := (Set.toFinite {T : Set V | S ⊆ T ∧ IsNonseparable G T}).exists_maximal
    ⟨S, subset_rfl, hS⟩
  exact ⟨B, ⟨hB.prop.2, fun T hBT hT => hB.eq_of_ge ⟨hB.prop.1.trans hBT, hT⟩ hBT⟩, hB.prop.1⟩
end GraphBlocks
